module

public import PaperLib.Geometry.Complex.RiemannSphere
public import PaperLib.Geometry.Sphere.HemisphericalIsoperimetric
public import PaperLib.Meta.Megatheorem
public import TauCeti.Analysis.Complex.RiemannSurface.SphereMap
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The Riemann Sphere Homeomorphism and Ahlfors' Covering Surface Inequality

This module bridges the complex projective line `OnePoint ℂ` (equipped with its canonical
1-dimensional complex manifold structure from `TauCeti.Geometry.Manifold.Instances.OnePoint.Basic`)
and the Euclidean unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` via explicit
stereographic projection `PaperLib.Complex.riemannSphereHomeomorph`, defines spherical covering area
and spherical boundary variation length, states Ahlfors' Second Fundamental Theorem for covering
surfaces (`PaperLib.Complex.ahlfors_covering_surface_inequality`), and derives finite-real,
meromorphic, and Picard three-point covering corollaries.

## Main declarations

* `PaperLib.Complex.northPole`, `PaperLib.Complex.stereographicInvSphere`,
  `PaperLib.Complex.riemannSphereHomeomorph`: homeomorphism
  `OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` sending `0` to `(0, 0, -1)`, `1`
  to `(1, 0, 0)`, and `∞` to `(0, 0, 1)`.
* `PaperLib.Complex.sphericalMetricDensity`: the spherical conformal factor `2 / (1 + ‖z‖ ^ 2)`.
* `PaperLib.Complex.sphericalCoveringAreaENNReal`, `PaperLib.Complex.sphericalCoveringArea`:
  spherical area of the covering image of `f : ℂ → OnePoint ℂ` over `U : Set ℂ`, counted with
  multiplicity via fiber cardinalities integrated against
  `(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`.
* `PaperLib.Complex.sphericalBoundaryLengthENNReal`, `PaperLib.Complex.sphericalBoundaryLength`:
  geodesic spherical variation length along the circle `θ ↦ c + r * exp (I * θ)` (`θ ∈ [0, 2π]`).
* `PaperLib.Complex.ahlfors_covering_surface_inequality`: Ahlfors' covering surface inequality
  (1935) for `q ≥ 3` target points on `OnePoint ℂ` as a canonical missing-pillar `megatheorem`.
* `PaperLib.Complex.ahlfors_covering_surface_inequality_real`,
  `PaperLib.Complex.ahlfors_meromorphic_inequality`,
  `PaperLib.Complex.ahlfors_three_point_inequalityENNReal`,
  `PaperLib.Complex.ahlfors_three_point_inequality`: `@[megatheorem_corollary]` consequences for
  finite-length maps, meromorphic `sphereMap`s, and maps omitting `{0, 1, ∞}`.
* `PaperLib.Complex.riemannSphereHomeomorph_zero_one_infty_distinct`,
  `PaperLib.Complex.sphericalCoveringAreaENNReal_const`,
  `PaperLib.Complex.sphericalCoveringArea_const`,
  `PaperLib.Complex.sphericalBoundaryLengthENNReal_const`,
  `PaperLib.Complex.sphericalBoundaryLength_const`,
  `PaperLib.Complex.sphericalCoveringAreaENNReal_coe_ball`,
  `PaperLib.Complex.sphericalBoundaryLengthENNReal_coe_unitCircle`,
  `PaperLib.Complex.ahlfors_sharpness_not_holomorphic`: standard-Lean-axioms witnesses.

## Source correspondence

* Literature:
  - L. V. Ahlfors, *Zur Theorie der Überlagerungsflächen*, Acta Math. 65 (1935), 157–194.
  - W. K. Hayman, *Meromorphic Functions*, Oxford University Press, 1964, Chapter 5.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology
open scoped ENNReal Manifold RealInnerProductSpace

namespace PaperLib.Complex

/-! ### Stereographic Homeomorphism between `OnePoint ℂ` and `S² ⊆ ℝ³` -/

/-- The north pole `(0, 0, 1)` on the unit 2-sphere `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def northPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 ![0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩

private lemma coe_northPole (i : Fin 3) :
    ((northPole : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) i =
      ![0, 0, 1] i :=
  rfl

/-- Inverse stereographic projection sending `z : ℂ` into `S² ⊆ EuclideanSpace ℝ (Fin 3)`. -/
def stereographicInvSphere (z : ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 (stereographicInv z), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three, ← Real.sqrt_one]
    congr 1
    simpa only [Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp] using stereographicInv_norm_sq z⟩

private lemma coe_stereographicInvSphere (z : ℂ) :
    ((stereographicInvSphere z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 (stereographicInv z) :=
  rfl

private lemma continuous_stereographicInvSphere : Continuous stereographicInvSphere := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun z : ℂ ↦ 2 * z.re / (‖z‖ ^ 2 + 1)
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  · change Continuous fun z : ℂ ↦ 2 * z.im / (‖z‖ ^ 2 + 1)
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity
  · change Continuous fun z : ℂ ↦ (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)
    exact Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity

private lemma stereographicInvSphere_ne_northPole (z : ℂ) :
    stereographicInvSphere z ≠ northPole := by
  intro h
  have h2 := congrArg (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 3)) 2) h
  exact stereographicInv_two_ne_one z h2

private lemma two_ne_one_of_ne_northPole
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ≠ northPole) :
    (x : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
  intro h2
  apply hx
  have hnorm : ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
    have hs := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hs, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have h01 : ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 = 0 := by
    rw [h2] at hnorm
    linarith
  have h0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
  have h1 : (x : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    nlinarith [sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((x : EuclideanSpace ℝ (Fin 3)) 1)]
  ext i
  fin_cases i <;> simp [northPole, h0, h1, h2]

private lemma stereographicInvSphere_stereographicProj
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ≠ northPole) :
    stereographicInvSphere (stereographicProj (x : EuclideanSpace ℝ (Fin 3)).ofLp) = x := by
  have hnorm : ((x : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
      ((x : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
    have hs := mem_sphere_zero_iff_norm.mp x.2
    have hsq : ‖(x : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hs, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  apply Subtype.ext
  ext i
  exact congrFun (stereographicInv_stereographicProj hnorm (two_ne_one_of_ne_northPole hx)) i

private lemma range_stereographicInvSphere :
    range stereographicInvSphere =
      ({northPole}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  ext x
  simp only [mem_range, mem_compl_iff, mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact stereographicInvSphere_ne_northPole z
  · intro hx
    exact ⟨stereographicProj (x : EuclideanSpace ℝ (Fin 3)).ofLp,
      stereographicInvSphere_stereographicProj hx⟩

private lemma isEmbedding_stereographicInvSphere :
    Topology.IsEmbedding stereographicInvSphere := by
  let g : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ :=
    fun y ↦ stereographicProj (y : EuclideanSpace ℝ (Fin 3)).ofLp
  have hg_inv : ∀ w : ℂ, g (stereographicInvSphere w) = w := fun w ↦
    stereographicProj_stereographicInv w
  have hg_cont : ∀ w : ℂ, ContinuousAt g (stereographicInvSphere w) := fun w ↦ by
    have hden : (1 : ℂ) -
        ((stereographicInvSphere w : EuclideanSpace ℝ (Fin 3)) 2 : ℂ) ≠ 0 := by
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re] at hre
      change 1 - stereographicInv w 2 = 0 at hre
      exact stereographicInv_two_ne_one w (by linarith)
    change ContinuousAt
      (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (((y : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
          Complex.I * ((y : EuclideanSpace ℝ (Fin 3)) 1 : ℂ)) /
        (1 - ((y : EuclideanSpace ℝ (Fin 3)) 2 : ℂ))) (stereographicInvSphere w)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hden
  have hinj : Function.Injective stereographicInvSphere := fun x y h ↦
    stereographicInv_injective (by
      have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (p : EuclideanSpace ℝ (Fin 3)).ofLp) h
      simpa only [coe_stereographicInvSphere, WithLp.ofLp_toLp] using h1)
  refine Topology.IsEmbedding.mk (Topology.isInducing_iff_nhds.mpr fun w ↦ ?_) hinj
  refine le_antisymm continuous_stereographicInvSphere.continuousAt.tendsto.le_comap ?_
  intro s hs
  refine Filter.mem_comap.mpr ⟨g ⁻¹' s, ?_, fun z hz ↦ ?_⟩
  · exact (hg_cont w).preimage_mem_nhds (by simpa only [mem_preimage, hg_inv w] using hs)
  · simp only [mem_preimage, hg_inv z] at hz
    exact hz

/-- Canonical stereographic homeomorphism `OnePoint ℂ ≃ₜ S²` mapping `0 ↦ (0, 0, -1)`,
`1 ↦ (1, 0, 0)`, and `∞ ↦ (0, 0, 1)`. -/
def riemannSphereHomeomorph : OnePoint ℂ ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  OnePoint.equivOfIsEmbeddingOfRangeEq northPole stereographicInvSphere
    isEmbedding_stereographicInvSphere range_stereographicInvSphere

/-- On finite complex numbers `z : ℂ`, `riemannSphereHomeomorph` acts by `stereographicInvSphere`.
-/
@[simp]
theorem riemannSphereHomeomorph_coe (z : ℂ) :
    riemannSphereHomeomorph (z : OnePoint ℂ) = stereographicInvSphere z :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe northPole stereographicInvSphere
    isEmbedding_stereographicInvSphere range_stereographicInvSphere z

/-- `riemannSphereHomeomorph` sends `∞` to `northPole` (`(0, 0, 1)`). -/
@[simp]
theorem riemannSphereHomeomorph_infty :
    riemannSphereHomeomorph (OnePoint.infty : OnePoint ℂ) = northPole :=
  OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty northPole stereographicInvSphere
    isEmbedding_stereographicInvSphere range_stereographicInvSphere

/-- `riemannSphereHomeomorph` sends `0` to `(0, 0, -1)`. -/
theorem riemannSphereHomeomorph_zero :
    ((riemannSphereHomeomorph ((0 : ℂ) : OnePoint ℂ) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![0, 0, -1] := by
  rw [riemannSphereHomeomorph_coe, coe_stereographicInvSphere]
  ext i
  fin_cases i <;> simp

/-- `riemannSphereHomeomorph` sends `1` to `(1, 0, 0)`. -/
theorem riemannSphereHomeomorph_one :
    ((riemannSphereHomeomorph ((1 : ℂ) : OnePoint ℂ) :
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![1, 0, 0] := by
  rw [riemannSphereHomeomorph_coe, coe_stereographicInvSphere]
  ext i
  fin_cases i <;> norm_num

/-- Inverse stereographic projection recovers `stereographicProj` off `northPole`. -/
theorem riemannSphereHomeomorph_symm_coe
    {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x ≠ northPole) :
    riemannSphereHomeomorph.symm x =
      (stereographicProj (x : EuclideanSpace ℝ (Fin 3)).ofLp : OnePoint ℂ) := by
  apply riemannSphereHomeomorph.injective
  rw [riemannSphereHomeomorph.apply_symm_apply, riemannSphereHomeomorph_coe]
  exact (stereographicInvSphere_stereographicProj hx).symm

/-- The three marked points `0`, `1`, and `∞` have pairwise distinct images on `S²`. -/
theorem riemannSphereHomeomorph_zero_one_infty_distinct :
    riemannSphereHomeomorph ((0 : ℂ) : OnePoint ℂ) ≠
        riemannSphereHomeomorph ((1 : ℂ) : OnePoint ℂ) ∧
      riemannSphereHomeomorph ((0 : ℂ) : OnePoint ℂ) ≠
        riemannSphereHomeomorph (OnePoint.infty : OnePoint ℂ) ∧
      riemannSphereHomeomorph ((1 : ℂ) : OnePoint ℂ) ≠
        riemannSphereHomeomorph (OnePoint.infty : OnePoint ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      (p : EuclideanSpace ℝ (Fin 3)) 0) h
    rw [riemannSphereHomeomorph_zero, riemannSphereHomeomorph_one] at h0
    norm_num at h0
  · rw [riemannSphereHomeomorph_coe, riemannSphereHomeomorph_infty]
    exact stereographicInvSphere_ne_northPole 0
  · rw [riemannSphereHomeomorph_coe, riemannSphereHomeomorph_infty]
    exact stereographicInvSphere_ne_northPole 1

/-! ### Spherical Metric Density, Covering Area, and Boundary Length -/

/-- The spherical conformal density `ρ(z) = 2 / (1 + ‖z‖ ^ 2)` on `ℂ`. -/
def sphericalMetricDensity (z : ℂ) : ℝ :=
  2 / (1 + ‖z‖ ^ 2)

/-- Definitional unfolding of `PaperLib.Complex.sphericalMetricDensity`. -/
theorem sphericalMetricDensity_def (z : ℂ) :
    sphericalMetricDensity z = 2 / (1 + ‖z‖ ^ 2) :=
  (rfl)

/-- Extended-real spherical covering area of `f : ℂ → OnePoint ℂ` over `U : Set ℂ`, defined by
integrating fiber cardinalities on `S²` against spherical surface measure
`(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere`. -/
def sphericalCoveringAreaENNReal (f : ℂ → OnePoint ℂ) (U : Set ℂ) : ℝ≥0∞ :=
  ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ENat.toENNReal (U ∩ (fun z ↦ riemannSphereHomeomorph (f z)) ⁻¹' {y}).encard
    ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)

/-- Definitional unfolding of `PaperLib.Complex.sphericalCoveringAreaENNReal`. -/
theorem sphericalCoveringAreaENNReal_def (f : ℂ → OnePoint ℂ) (U : Set ℂ) :
    sphericalCoveringAreaENNReal f U =
      ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ENat.toENNReal (U ∩ (fun z ↦ riemannSphereHomeomorph (f z)) ⁻¹' {y}).encard
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) :=
  (rfl)

/-- Real-valued spherical covering area of `f : ℂ → OnePoint ℂ` over `U : Set ℂ`. -/
def sphericalCoveringArea (f : ℂ → OnePoint ℂ) (U : Set ℂ) : ℝ :=
  (sphericalCoveringAreaENNReal f U).toReal

/-- Definitional unfolding of `PaperLib.Complex.sphericalCoveringArea`. -/
theorem sphericalCoveringArea_def (f : ℂ → OnePoint ℂ) (U : Set ℂ) :
    sphericalCoveringArea f U = (sphericalCoveringAreaENNReal f U).toReal :=
  (rfl)

/-- Extended-real spherical boundary length of `g : ℂ → S²` along the circle
`θ ↦ c + r * exp (I * θ)` for `θ ∈ [0, 2π]`, defined via
`InnerProductGeometry.sphericalVariationOn`. -/
def sphericalBoundaryLengthENNReal (g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℂ) (r : ℝ) : ℝ≥0∞ :=
  InnerProductGeometry.sphericalVariationOn
    (fun θ : ℝ ↦ g (c + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (Set.Icc 0 (2 * Real.pi))

/-- Definitional unfolding of `PaperLib.Complex.sphericalBoundaryLengthENNReal`. -/
theorem sphericalBoundaryLengthENNReal_def
    (g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ) (r : ℝ) :
    sphericalBoundaryLengthENNReal g c r =
      InnerProductGeometry.sphericalVariationOn
        (fun θ : ℝ ↦ g (c + (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))
        (Set.Icc 0 (2 * Real.pi)) :=
  (rfl)

/-- Real-valued spherical boundary length of `g : ℂ → S²` along the circle `∂B(c, |r|)`. -/
def sphericalBoundaryLength (g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (c : ℂ) (r : ℝ) : ℝ :=
  (sphericalBoundaryLengthENNReal g c r).toReal

/-- Definitional unfolding of `PaperLib.Complex.sphericalBoundaryLength`. -/
theorem sphericalBoundaryLength_def
    (g : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ) (r : ℝ) :
    sphericalBoundaryLength g c r = (sphericalBoundaryLengthENNReal g c r).toReal :=
  (rfl)

/-! ### Standard-Lean-Axioms Base-Case Area and Length Computations -/

private lemma toSphere_singleton_fin3 (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      ({p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      v ≠ 0 ∧ ⟪(p : EuclideanSpace ℝ (Fin 3)), v⟫ = 0 := by
    by_cases h0 : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0
    · refine ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), ?_, ?_⟩
      · intro h
        have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
        simp at h'
      · rw [EuclideanSpace.inner_single_right]
        simp [h0]
    · refine ⟨(p : EuclideanSpace ℝ (Fin 3)) 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
          (p : EuclideanSpace ℝ (Fin 3)) 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ), ?_, ?_⟩
      · intro h
        apply h0
        have h' := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
        simpa only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, ne_eq, one_ne_zero,
          not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul, mul_zero, PiLp.single_eq_same,
          mul_one, zero_sub, PiLp.zero_apply, neg_eq_zero] using h'
      · rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
          EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp
        ring
  have hsub : ({p} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ⊆
      {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), v⟫ = 0} := by
    intro x hx
    rw [mem_singleton_iff] at hx
    subst hx
    simpa only [Set.mem_ofPred_eq, real_inner_comm] using hv.2
  exact measure_mono_null hsub (InnerProductGeometry.toSphere_volume_greatCircle_eq_zero hv.1)

/-- Any constant map `ℂ → OnePoint ℂ` has zero extended-real spherical covering area. -/
@[simp]
theorem sphericalCoveringAreaENNReal_const (a : OnePoint ℂ) (U : Set ℂ) :
    sphericalCoveringAreaENNReal (fun _ : ℂ ↦ a) U = 0 := by
  rw [sphericalCoveringAreaENNReal_def]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  have hnull : (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      ({riemannSphereHomeomorph a} : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) = 0 :=
    toSphere_singleton_fin3 (riemannSphereHomeomorph a)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null ?_ hnull
  intro y hy
  simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hy
  by_contra hne
  apply hy
  have hempty : U ∩ (fun _ : ℂ ↦ riemannSphereHomeomorph a) ⁻¹' {y} = ∅ := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
      not_and]
    intro _ heq
    exact hne (by simpa only [mem_singleton_iff] using heq.symm)
  rw [hempty, encard_empty, ENat.toENNReal_zero]

/-- Any constant map `ℂ → OnePoint ℂ` has zero real-valued spherical covering area. -/
@[simp]
theorem sphericalCoveringArea_const (a : OnePoint ℂ) (U : Set ℂ) :
    sphericalCoveringArea (fun _ : ℂ ↦ a) U = 0 := by
  simp only [sphericalCoveringArea_def, sphericalCoveringAreaENNReal_const, ENNReal.toReal_zero]

/-- Any constant map `ℂ → S²` has zero extended-real spherical boundary length on any circle. -/
@[simp]
theorem sphericalBoundaryLengthENNReal_const
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ) (r : ℝ) :
    sphericalBoundaryLengthENNReal (fun _ : ℂ ↦ p) c r = 0 := by
  rw [sphericalBoundaryLengthENNReal_def]
  exact InnerProductGeometry.sphericalVariationOn_const p (Set.Icc 0 (2 * Real.pi))

/-- Any constant map `ℂ → S²` has zero real-valued spherical boundary length on any circle. -/
@[simp]
theorem sphericalBoundaryLength_const
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (c : ℂ) (r : ℝ) :
    sphericalBoundaryLength (fun _ : ℂ ↦ p) c r = 0 := by
  simp only [sphericalBoundaryLength_def, sphericalBoundaryLengthENNReal_const, ENNReal.toReal_zero]

/-- Under standard Lean axioms, the canonical embedding `ℂ → OnePoint ℂ` covers the open lower
hemisphere over `Metric.ball 0 1` with spherical area `2π`. -/
theorem sphericalCoveringAreaENNReal_coe_ball :
    sphericalCoveringAreaENNReal ((↑) : ℂ → OnePoint ℂ) (ball 0 1) =
      ENNReal.ofReal (2 * Real.pi) := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he₂_ne : (-e₂ : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h
    norm_num [e₂] at h2
  have hind : (fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ENat.toENNReal
        (ball 0 1 ∩ (fun z : ℂ ↦ riemannSphereHomeomorph (z : OnePoint ℂ)) ⁻¹' {y}).encard) =
      (openHemisphere (-e₂)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext y
    by_cases hy : y ∈ openHemisphere (-e₂)
    · have hy2_neg : (y : EuclideanSpace ℝ (Fin 3)) 2 < 0 := by
        have hm := mem_openHemisphere.mp hy
        rw [inner_neg_right] at hm
        change 0 < -⟪(y : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single (2 : Fin 3) 1⟫ at hm
        rw [EuclideanSpace.inner_single_right] at hm
        simp at hm
        linarith
      have hy_ne : y ≠ northPole := by
        intro h
        rw [h] at hy2_neg
        norm_num [northPole] at hy2_neg
      set z₀ : ℂ := stereographicProj (y : EuclideanSpace ℝ (Fin 3)).ofLp
      have hz₀_eq : stereographicInvSphere z₀ = y := stereographicInvSphere_stereographicProj hy_ne
      have hy_norm : ((y : EuclideanSpace ℝ (Fin 3)) 0) ^ 2 +
          ((y : EuclideanSpace ℝ (Fin 3)) 1) ^ 2 +
          ((y : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 = 1 := by
        have hs := mem_sphere_zero_iff_norm.mp y.2
        have hsq : ‖(y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hs, one_pow]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
        simpa only [Real.norm_eq_abs, sq_abs] using hsq
      have hz₀_norm_sq : ‖z₀‖ ^ 2 =
          (1 + (y : EuclideanSpace ℝ (Fin 3)) 2) / (1 - (y : EuclideanSpace ℝ (Fin 3)) 2) :=
        norm_sq_stereographicProj hy_norm (two_ne_one_of_ne_northPole hy_ne)
      have hz₀_lt_one : ‖z₀‖ < 1 := by
        have hden : 0 < 1 - (y : EuclideanSpace ℝ (Fin 3)) 2 := by linarith
        have hsq_lt : ‖z₀‖ ^ 2 < 1 := by
          rw [hz₀_norm_sq, div_lt_one hden]
          linarith
        nlinarith [norm_nonneg z₀]
      have hset : ball 0 1 ∩
          (fun z : ℂ ↦ riemannSphereHomeomorph (z : OnePoint ℂ)) ⁻¹' {y} = {z₀} := by
        ext z
        simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_preimage, mem_singleton_iff,
          riemannSphereHomeomorph_coe]
        constructor
        · rintro ⟨_, hzy⟩
          rw [← hz₀_eq, ← riemannSphereHomeomorph_coe, ← riemannSphereHomeomorph_coe] at hzy
          exact OnePoint.coe_injective (riemannSphereHomeomorph.injective hzy)
        · rintro rfl
          exact ⟨hz₀_lt_one, hz₀_eq⟩
      rw [hset, Set.indicator_of_mem hy, encard_singleton]
      simp
    · have hy2_nonneg : 0 ≤ (y : EuclideanSpace ℝ (Fin 3)) 2 := by
        rw [mem_openHemisphere, inner_neg_right, not_lt] at hy
        change -⟪(y : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single (2 : Fin 3) 1⟫ ≤ 0 at hy
        rw [EuclideanSpace.inner_single_right] at hy
        simp at hy
        linarith
      have hset : ball 0 1 ∩
          (fun z : ℂ ↦ riemannSphereHomeomorph (z : OnePoint ℂ)) ⁻¹' {y} = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_preimage, mem_singleton_iff,
          riemannSphereHomeomorph_coe, mem_empty_iff_false, iff_false, not_and]
        intro hz hzy
        have hz2 : (stereographicInvSphere z : EuclideanSpace ℝ (Fin 3)) 2 =
            (y : EuclideanSpace ℝ (Fin 3)) 2 :=
          congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            (p : EuclideanSpace ℝ (Fin 3)) 2) hzy
        change stereographicInv z 2 = (y : EuclideanSpace ℝ (Fin 3)) 2 at hz2
        rw [stereographicInv_two] at hz2
        have hden : 0 < ‖z‖ ^ 2 + 1 := by positivity
        have hnum : 0 ≤ ‖z‖ ^ 2 - 1 := by
          have := mul_nonneg (hz2.symm ▸ hy2_nonneg) hden.le
          rwa [div_mul_cancel₀ _ hden.ne'] at this
        nlinarith [norm_nonneg z]
      rw [hset, Set.indicator_of_notMem hy, encard_empty, ENat.toENNReal_zero]
  rw [sphericalCoveringAreaENNReal_def, hind,
    lintegral_indicator (isOpen_openHemisphere (-e₂)).measurableSet,
    setLIntegral_const]
  rw [one_mul, InnerProductGeometry.toSphere_volume_openHemisphere_fin3 he₂_ne]

/-- Under standard Lean axioms, the canonical embedding `ℂ → OnePoint ℂ` maps the unit circle
`∂B(0, 1)` to the equator of `S²` with geodesic length `2π`. -/
theorem sphericalBoundaryLengthENNReal_coe_unitCircle :
    sphericalBoundaryLengthENNReal (fun z : ℂ ↦ riemannSphereHomeomorph (z : OnePoint ℂ)) 0 1 =
      ENNReal.ofReal (2 * Real.pi) := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  let e₁ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 1, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num⟩
  have h01 : ⟪(e₀ : EuclideanSpace ℝ (Fin 3)), (e₁ : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
    simp [e₀, e₁, PiLp.inner_apply, Fin.sum_univ_three]
  have hcurve : (fun θ : ℝ ↦
      riemannSphereHomeomorph (((0 : ℂ) + (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) : ℂ) :
        OnePoint ℂ)) = fun θ : ℝ ↦ TauCeti.greatCircle e₀ e₁ h01 θ := by
    funext θ
    rw [zero_add, one_mul, mul_comm Complex.I (θ : ℂ), riemannSphereHomeomorph_coe]
    apply Subtype.ext
    ext i
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I θ
    rw [coe_stereographicInvSphere, TauCeti.coe_greatCircle_apply]
    fin_cases i
    · change stereographicInv (Complex.exp ((θ : ℂ) * Complex.I)) 0 =
        Real.cos θ * (e₀ : EuclideanSpace ℝ (Fin 3)) 0 +
          Real.sin θ * (e₁ : EuclideanSpace ℝ (Fin 3)) 0
      simp only [stereographicInv_zero, hnorm, one_pow, Complex.exp_ofReal_mul_I_re]
      norm_num [e₀, e₁]
    · change stereographicInv (Complex.exp ((θ : ℂ) * Complex.I)) 1 =
        Real.cos θ * (e₀ : EuclideanSpace ℝ (Fin 3)) 1 +
          Real.sin θ * (e₁ : EuclideanSpace ℝ (Fin 3)) 1
      simp only [stereographicInv_one, hnorm, one_pow, Complex.exp_ofReal_mul_I_im]
      norm_num [e₀, e₁]
    · change stereographicInv (Complex.exp ((θ : ℂ) * Complex.I)) 2 =
        Real.cos θ * (e₀ : EuclideanSpace ℝ (Fin 3)) 2 +
          Real.sin θ * (e₁ : EuclideanSpace ℝ (Fin 3)) 2
      simp only [stereographicInv_two, hnorm, one_pow, sub_self, zero_div]
      norm_num [e₀, e₁]
  rw [sphericalBoundaryLengthENNReal_def]
  have hcast : ((1 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp_rw [hcast, hcurve]
  simpa only [sub_zero] using
    InnerProductGeometry.sphericalVariationOn_greatCircle e₀ e₁ h01 h2pi

/-! ### Ahlfors' Covering Surface Inequality (1935) and Corollaries -/

/-- **Ahlfors' Covering Surface Inequality** (Second Fundamental Theorem for covering surfaces,
L. V. Ahlfors, 1935): for any `q ≥ 3` pairwise distinct points `a : Fin q → OnePoint ℂ`, there
exists a constant `h > 0` (depending only on `a`) such that every holomorphic map
`f : U → OnePoint ℂ` on an open neighborhood `U` of `closedBall 0 1` satisfies
`(q - 2) * (A(f, B(0, 1)) / (4π)) ≤ ∑ m, n(f, a_m) + h * L(f, ∂B(0, 1))` in `ℝ≥0∞`, where
`n(f, a_m)` counts distinct preimages of `a_m` in `B(0, 1)`. -/
megatheorem ahlfors_covering_surface_inequality
    {q : ℕ} (hq : 3 ≤ q) (a : Fin q → OnePoint ℂ) (ha : Function.Injective a) :
    ∃ h : ℝ, 0 < h ∧
      ∀ (f : ℂ → OnePoint ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U →
        ((q - 2 : ℕ) : ℝ≥0∞) *
            (sphericalCoveringAreaENNReal f (ball 0 1) / ENNReal.ofReal (4 * Real.pi)) ≤
          (∑ m : Fin q, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) +
            ENNReal.ofReal h *
              sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1

/-- Real-valued Ahlfors covering surface inequality when the preimage counts
`f ⁻¹' {a m} ∩ B(0, 1)` and the boundary length `L(f, ∂B(0, 1))` are finite. -/
@[megatheorem_corollary]
theorem ahlfors_covering_surface_inequality_real
    {q : ℕ} (hq : 3 ≤ q) (a : Fin q → OnePoint ℂ) (ha : Function.Injective a) :
    ∃ h : ℝ, 0 < h ∧
      ∀ (f : ℂ → OnePoint ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U →
        (∀ m : Fin q, (ball 0 1 ∩ f ⁻¹' {a m}).Finite) →
        sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 ≠ ⊤ →
        ((q : ℝ) - 2) * (sphericalCoveringArea f (ball 0 1) / (4 * Real.pi)) ≤
          (∑ m : Fin q, ((ball 0 1 ∩ f ⁻¹' {a m}).ncard : ℝ)) +
            h * sphericalBoundaryLength (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 := by
  obtain ⟨h, hh_pos, hmain⟩ := ahlfors_covering_surface_inequality hq a ha
  refine ⟨h, hh_pos, fun f U hUopen hUsub hf hfin hLfin ↦ ?_⟩
  have hineq := hmain f U hUopen hUsub hf
  have hRHS_ne_top :
      (∑ m : Fin q, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) +
        ENNReal.ofReal h *
          sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 ≠ ⊤ := by
    refine ENNReal.add_ne_top.mpr ⟨?_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin⟩
    rw [ENNReal.sum_ne_top]
    intro m _
    rw [← (hfin m).cast_ncard_eq, ENat.toENNReal_coe]
    exact ENNReal.natCast_ne_top _
  have htoReal := ENNReal.toReal_mono hRHS_ne_top hineq
  have hq_sub : (((q - 2 : ℕ) : ℝ≥0∞)).toReal = (q : ℝ) - 2 := by
    rw [ENNReal.toReal_natCast, Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  rw [ENNReal.toReal_mul, hq_sub, ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity),
    ← sphericalCoveringArea_def, ENNReal.toReal_add (by
      rw [ENNReal.sum_ne_top]
      intro m _
      rw [← (hfin m).cast_ncard_eq, ENat.toENNReal_coe]
      exact ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hh_pos.le, ← sphericalBoundaryLength_def,
    ENNReal.toReal_sum (fun m _ ↦ by
      rw [← (hfin m).cast_ncard_eq, ENat.toENNReal_coe]
      exact ENNReal.natCast_ne_top _)] at htoReal
  have hncard :
      (∑ m : Fin q, (ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard).toReal) =
        ∑ m : Fin q, ((ball 0 1 ∩ f ⁻¹' {a m}).ncard : ℝ) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← (hfin m).cast_ncard_eq, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  linarith

/-- Ahlfors' covering surface inequality specialized to `TauCeti.RiemannSurface.sphereMap f` for a
meromorphic function `f : ℂ → ℂ` on an open neighborhood `U` of `closedBall 0 1`. -/
@[megatheorem_corollary]
theorem ahlfors_meromorphic_inequality
    {q : ℕ} (hq : 3 ≤ q) (a : Fin q → OnePoint ℂ) (ha : Function.Injective a) :
    ∃ h : ℝ, 0 < h ∧
      ∀ (f : ℂ → ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        (∀ z ∈ U, TauCeti.RiemannSurface.MeromorphicAt f z) →
        ((q - 2 : ℕ) : ℝ≥0∞) *
            (sphericalCoveringAreaENNReal (TauCeti.RiemannSurface.sphereMap f) (ball 0 1) /
              ENNReal.ofReal (4 * Real.pi)) ≤
          (∑ m : Fin q,
            ENat.toENNReal (ball 0 1 ∩ (TauCeti.RiemannSurface.sphereMap f) ⁻¹' {a m}).encard) +
            ENNReal.ofReal h *
              sphericalBoundaryLengthENNReal
                (fun z ↦ riemannSphereHomeomorph (TauCeti.RiemannSurface.sphereMap f z)) 0 1 := by
  obtain ⟨h, hh_pos, hmain⟩ := ahlfors_covering_surface_inequality hq a ha
  refine ⟨h, hh_pos, fun f U hUopen hUsub hmero ↦ ?_⟩
  refine hmain (TauCeti.RiemannSurface.sphereMap f) U hUopen hUsub fun z hz ↦ ?_
  exact (TauCeti.RiemannSurface.mdifferentiableAt_sphereMap (hmero z hz)).mdifferentiableWithinAt

/-- Extended-real Ahlfors three-point area--length inequality for holomorphic maps
`f : U → OnePoint ℂ` omitting `{0, 1, ∞}` on `Metric.ball 0 1`. -/
@[megatheorem_corollary]
theorem ahlfors_three_point_inequalityENNReal :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℂ → OnePoint ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U →
        (∀ z ∈ ball 0 1, f z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f z ≠ ((1 : ℂ) : OnePoint ℂ) ∧
          f z ≠ (OnePoint.infty : OnePoint ℂ)) →
        sphericalCoveringAreaENNReal f (ball 0 1) ≤
          ENNReal.ofReal C *
            sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 := by
  let a : Fin 3 → OnePoint ℂ :=
    ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
  have ha : Function.Injective a := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [a, OnePoint.coe_ne_infty, OnePoint.infty_ne_coe] at hij ⊢
  obtain ⟨h, hh_pos, hmain⟩ := ahlfors_covering_surface_inequality (q := 3) (le_refl 3) a ha
  refine ⟨4 * Real.pi * h, by positivity, fun f U hUopen hUsub hf h_omit ↦ ?_⟩
  have hineq := hmain f U hUopen hUsub hf
  have hsum_zero :
      (∑ m : Fin 3, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hempty : ball 0 1 ∩ f ⁻¹' {a m} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hz hfz
      rcases h_omit z hz with ⟨h0, h1, hinf⟩
      fin_cases m
      · exact h0 (by simpa [a] using hfz)
      · exact h1 (by simpa [a] using hfz)
      · exact hinf (by simpa [a] using hfz)
    rw [hempty, encard_empty, ENat.toENNReal_zero]
  rw [hsum_zero, zero_add, show ((3 - 2 : ℕ) : ℝ≥0∞) = 1 by norm_num, one_mul] at hineq
  have hpi_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (4 * Real.pi) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hmul :
      (sphericalCoveringAreaENNReal f (ball 0 1) / ENNReal.ofReal (4 * Real.pi)) *
          ENNReal.ofReal (4 * Real.pi) ≤
        (ENNReal.ofReal h *
            sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1) *
          ENNReal.ofReal (4 * Real.pi) := by
    gcongr
  rw [ENNReal.div_mul_cancel hpi_pos.ne' ENNReal.ofReal_ne_top] at hmul
  refine hmul.trans_eq ?_
  rw [mul_assoc, mul_comm (sphericalBoundaryLengthENNReal _ 0 1) _, ← mul_assoc,
    ← ENNReal.ofReal_mul hh_pos.le, mul_comm h (4 * Real.pi)]

/-- Real-valued Ahlfors three-point area--length inequality for holomorphic maps
`f : U → OnePoint ℂ` omitting `{0, 1, ∞}` on `Metric.ball 0 1` with finite boundary length. -/
@[megatheorem_corollary]
theorem ahlfors_three_point_inequality :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℂ → OnePoint ℂ) (U : Set ℂ), IsOpen U → closedBall 0 1 ⊆ U →
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U →
        (∀ z ∈ ball 0 1, f z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f z ≠ ((1 : ℂ) : OnePoint ℂ) ∧
          f z ≠ (OnePoint.infty : OnePoint ℂ)) →
        sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 ≠ ⊤ →
        sphericalCoveringArea f (ball 0 1) ≤
          C * sphericalBoundaryLength (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 := by
  obtain ⟨C, hC_pos, hmain⟩ := ahlfors_three_point_inequalityENNReal
  refine ⟨C, hC_pos, fun f U hUopen hUsub hf h_omit hLfin ↦ ?_⟩
  have hfin_rhs :
      ENNReal.ofReal C *
        sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLfin
  have htoReal := ENNReal.toReal_mono hfin_rhs (hmain f U hUopen hUsub hf h_omit)
  simpa only [sphericalCoveringArea_def, sphericalBoundaryLength_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC_pos.le] using htoReal

/-- Hypothesis-sharpness counterexample under standard Lean axioms showing that
`MDifferentiableOn` cannot be dropped from `ahlfors_covering_surface_inequality` even for globally
continuous maps: there exists a continuous map `f : ℂ → OnePoint ℂ` omitting `{0, 1, ∞}` on `ℂ`
with zero boundary length on `∂B(0, 1)` and strictly positive spherical covering area on `B(0, 1)`,
violating the three-point bound for every constant `h : ℝ`. -/
theorem ahlfors_sharpness_not_holomorphic :
    let a : Fin 3 → OnePoint ℂ :=
      ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
    ∃ f : ℂ → OnePoint ℂ, Continuous f ∧
      (∀ z : ℂ, f z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f z ≠ ((1 : ℂ) : OnePoint ℂ) ∧
        f z ≠ (OnePoint.infty : OnePoint ℂ)) ∧
      sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 = 0 ∧
      0 < sphericalCoveringAreaENNReal f (ball 0 1) ∧
      ∀ h : ℝ,
        (∑ m : Fin 3, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) +
          ENNReal.ofReal h *
            sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 <
        ((3 - 2 : ℕ) : ℝ≥0∞) *
          (sphericalCoveringAreaENNReal f (ball 0 1) / ENNReal.ofReal (4 * Real.pi)) := by
  dsimp only
  let a : Fin 3 → OnePoint ℂ :=
    ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty]
  let s : ℂ → ℝ := fun z ↦ max 0 (min 1 (2 - 4 * ‖z‖))
  let w : ℂ → ℂ := fun z ↦ 2 + (s z) • z
  let f : ℂ → OnePoint ℂ := fun z ↦ (w z : OnePoint ℂ)
  have hs_cont : Continuous s :=
    continuous_const.max (continuous_const.min (continuous_const.sub (by fun_prop)))
  have hw_cont : Continuous w := continuous_const.add (hs_cont.smul continuous_id)
  have hf_cont : Continuous f := OnePoint.continuous_coe.comp hw_cont
  have hs_nonneg : ∀ z : ℂ, 0 ≤ s z := fun _ ↦ le_max_left _ _
  have hs_le_one : ∀ z : ℂ, s z ≤ 1 := fun _ ↦ max_le zero_le_one (min_le_left _ _)
  have hw_ball : ∀ z : ℂ, ‖w z - 2‖ < 1 / 2 := by
    intro z
    change ‖(2 + (s z) • z) - 2‖ < 1 / 2
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs_nonneg z)]
    by_cases hz : ‖z‖ < 1 / 2
    · calc
        s z * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hs_le_one z) (norm_nonneg z)
        _ < 1 / 2 := by simpa only [one_mul] using hz
    · have hs0 : s z = 0 := by
        have hle : 2 - 4 * ‖z‖ ≤ 0 := by linarith [not_lt.mp hz]
        exact max_eq_left (min_le_of_right_le hle)
      rw [hs0, zero_mul]
      norm_num
  have hf_omit : ∀ z : ℂ,
      f z ≠ ((0 : ℂ) : OnePoint ℂ) ∧ f z ≠ ((1 : ℂ) : OnePoint ℂ) ∧
        f z ≠ (OnePoint.infty : OnePoint ℂ) := by
    intro z
    refine ⟨?_, ?_, OnePoint.coe_ne_infty (w z)⟩
    · intro h
      have hw0 : w z = 0 := OnePoint.coe_injective h
      have hlt := hw_ball z
      rw [hw0, zero_sub, norm_neg, norm_ofNat] at hlt
      norm_num at hlt
    · intro h
      have hw1 : w z = 1 := OnePoint.coe_injective h
      have hlt := hw_ball z
      rw [hw1] at hlt
      norm_num at hlt
  have hL_zero :
      sphericalBoundaryLengthENNReal (fun z ↦ riemannSphereHomeomorph (f z)) 0 1 = 0 := by
    rw [sphericalBoundaryLengthENNReal_def]
    have hconst : (fun θ : ℝ ↦
        riemannSphereHomeomorph (f ((0 : ℂ) + (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))) =
        fun _ : ℝ ↦ riemannSphereHomeomorph ((2 : ℂ) : OnePoint ℂ) := by
      funext θ
      have hnorm : ‖(0 : ℂ) + (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
        rw [zero_add, one_mul, mul_comm Complex.I (θ : ℂ)]
        exact Complex.norm_exp_ofReal_mul_I θ
      have hs0 : s ((0 : ℂ) + (1 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
        dsimp only [s]
        rw [hnorm]
        norm_num
      simp only [f, w, hs0, zero_smul, add_zero]
    have hcast : ((1 : ℝ) : ℂ) = (1 : ℂ) := by norm_num
    simp_rw [hcast, hconst]
    exact InnerProductGeometry.sphericalVariationOn_const _ _
  have hA_pos : 0 < sphericalCoveringAreaENNReal f (ball 0 1) := by
    let V : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      riemannSphereHomeomorph.symm ⁻¹' (((↑) : ℂ → OnePoint ℂ) '' ball (2 : ℂ) (1 / 4))
    have hV_open : IsOpen V :=
      (OnePoint.isOpen_image_coe.mpr isOpen_ball).preimage riemannSphereHomeomorph.symm.continuous
    have hV_ne : V.Nonempty :=
      ⟨riemannSphereHomeomorph ((2 : ℂ) : OnePoint ℂ), by
        refine ⟨(2 : ℂ), Metric.mem_ball_self (by norm_num), ?_⟩
        exact (riemannSphereHomeomorph.symm_apply_apply _).symm⟩
    have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere V :=
      hV_open.measure_pos _ hV_ne
    have hle : V.indicator (1 : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ≥0∞) ≤
        fun y ↦ ENat.toENNReal
          (ball 0 1 ∩ (fun z ↦ riemannSphereHomeomorph (f z)) ⁻¹' {y}).encard := by
      intro y
      by_cases hy : y ∈ V
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        rcases hy with ⟨u, hu_ball, hy_eq⟩
        have hy_apply : riemannSphereHomeomorph (u : OnePoint ℂ) = y := by
          rw [hy_eq, riemannSphereHomeomorph.apply_symm_apply]
        set z₀ : ℂ := u - 2
        have hz₀_lt : ‖z₀‖ < 1 / 4 := by
          simpa only [z₀, mem_ball, dist_eq_norm] using hu_ball
        have hz₀_ball : z₀ ∈ ball 0 1 := by
          rw [mem_ball, dist_zero_right]
          linarith
        have hs1 : s z₀ = 1 := by
          dsimp only [s]
          have hge : 1 ≤ 2 - 4 * ‖z₀‖ := by linarith
          rw [min_eq_left hge, max_eq_right zero_le_one]
        have hf_z₀ : riemannSphereHomeomorph (f z₀) = y := by
          have hwz₀ : w z₀ = u := by
            simp only [w, hs1, one_smul, z₀]
            ring
          simp only [f, hwz₀, hy_apply]
        have hne : (ball 0 1 ∩ (fun z ↦ riemannSphereHomeomorph (f z)) ⁻¹' {y}).Nonempty :=
          ⟨z₀, hz₀_ball, by simp [hf_z₀]⟩
        simpa only [ENat.toENNReal_one] using
          ENat.toENNReal_mono (Order.one_le_iff_pos.mpr hne.encard_pos)
      · rw [Set.indicator_of_notMem hy]
        exact bot_le
    have hmono := lintegral_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) hle
    rw [lintegral_indicator_one hV_open.measurableSet, ← sphericalCoveringAreaENNReal_def] at hmono
    exact lt_of_lt_of_le hV_pos hmono
  refine ⟨f, hf_cont, hf_omit, hL_zero, hA_pos, fun h ↦ ?_⟩
  have hsum_zero :
      (∑ m : Fin 3, ENat.toENNReal (ball 0 1 ∩ f ⁻¹' {a m}).encard) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hempty : ball 0 1 ∩ f ⁻¹' {a m} = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro _ hfz
      rcases hf_omit z with ⟨h0, h1, hinf⟩
      fin_cases m
      · exact h0 (by simpa [a] using hfz)
      · exact h1 (by simpa [a] using hfz)
      · exact hinf (by simpa [a] using hfz)
    rw [hempty, encard_empty, ENat.toENNReal_zero]
  rw [hsum_zero, hL_zero, mul_zero, zero_add, show ((3 - 2 : ℕ) : ℝ≥0∞) = 1 by norm_num,
    one_mul]
  exact ENNReal.div_pos hA_pos.ne' ENNReal.ofReal_ne_top

end PaperLib.Complex
