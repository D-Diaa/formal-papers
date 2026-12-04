module

public import PaperLib.Geometry.Integral.GeodesicXRayTransform.AttenuatedOperator
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.EuclideanDomain
public import PaperLib.Geometry.Integral.GeodesicXRayTransform.FourierSlice

import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Unit-Thickness Slab Ray Bundle, Santaló Validity, and X-Ray Injectivity on Euclidean Balls

Canonical transverse slab parametrization, phase-space Santaló validity, and unconditional
$L^\infty$ unattenuated X-ray injectivity on open Euclidean balls `Metric.ball (0 : E) r` in
finite-dimensional real inner product spaces `E` of dimension `2 ≤ Module.finrank ℝ E`:
1. Half-chord length
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallHalfChord`, incoming boundary
   entry point `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallEntryPoint`,
   straight-line chord geodesic
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallChordGeodesic`, exit time
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallExitTime`, open transverse slab
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallSlabSet`, and canonical ball ray
   bundle `PaperLib.Geometry.Integral.GeodesicXRayTransform.euclideanBallRayBundle`.
2. Endpoint and interior chord geometry on `Metric.sphere 0 r` and `Metric.ball 0 r`,
   boundary-to-boundary validity, and Liouville–Santaló validity
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.isSantaloRayBundle_euclideanBallRayBundle`.
3. Identification between `PaperLib.Geometry.Integral.GeodesicXRayTransform.parallelXRayProj` of
   zero-extended ball sources and
   `PaperLib.Geometry.Integral.GeodesicXRayTransform.attenuatedXRayTransform` at zero attenuation,
   unconditional $L^\infty$ injectivity (`isAttenuatedXRayInjective_zero_euclideanBallRayBundle`),
   $L^\infty$ difference uniqueness, continuous-source vanishing on `Metric.closedBall 0 r`, and
   planar separating witnesses (`exists_euclideanBall_separating_witnesses_euclidean2`) in
   `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`.

## Main declarations

All declarations below live in `namespace PaperLib.Geometry.Integral.GeodesicXRayTransform`:

* `euclideanBallHalfChord`, `euclideanBallEntryPoint`, `euclideanBallChordGeodesic`,
  `euclideanBallExitTime`, `euclideanBallSlabSet`, `euclideanBallRayBundle`
* `isBoundaryGeodesicRayBundle_euclideanBallRayBundle`,
  `isSantaloRayBundle_euclideanBallRayBundle`
* `parallelXRayProj_indicator_ball_of_le`,
  `parallelXRayProj_indicator_ball_eq_attenuatedXRayTransform`,
  `isAttenuatedXRayInjective_zero_euclideanBallRayBundle`,
  `ae_eq_of_unattenuated_euclideanBallRayBundle_ae_eq`,
  `eqOn_closedBall_of_unattenuated_euclideanBallRayBundle_ae_eq_zero`,
  `exists_euclideanBall_separating_witnesses_euclidean2`

## References

* F. Natterer, *The Mathematics of Computerized Tomography*, SIAM, 2001.
* V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, De Gruyter, 1994.
* L. A. Santaló, *Integral Geometry and Geometric Probability*, Cambridge University Press, 2004.
* K. T. Smith, D. C. Solmon, and S. L. Wagner, *Practical and mathematical aspects of the problem
  of reconstructing objects from radiographs*, Bull. Amer. Math. Soc. **83** (1977), 1227–1270.
* V. P. Krishnan, *A support theorem for the geodesic ray transform on functions*,
  J. Fourier Anal. Appl. **15** (2009), 515–520.
* G. Uhlmann and A. Vasy, *The inverse problem for the local geodesic ray transform*,
  Invent. Math. **205** (2016), 83–120.
-/

public noncomputable section

open CovariantDerivative MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.Geometry.Integral.GeodesicXRayTransform

/-! ### Transverse Slab Chord Parametrization on the Euclidean Ball -/

section ChordParametrization
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_slabProj :
    Continuous (fun q : Metric.sphere (0 : E) 1 × E ↦
      orthogonalHyperplaneProj (q.1 : E) q.2) :=
  continuous_orthogonalHyperplaneProj.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- Half-chord length `L_r(v, z) = √(max(0, r² - ‖y(v, z)‖²))` of the line through `q.2` in unit
direction `q.1` across `Metric.ball (0 : E) r`. -/
@[expose] def euclideanBallHalfChord (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) : ℝ :=
  Real.sqrt (max 0 (r ^ 2 - ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ^ 2))

/-- Evaluation formula for `euclideanBallHalfChord`. -/
@[simp, grind =]
theorem euclideanBallHalfChord_apply (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    euclideanBallHalfChord r q =
      Real.sqrt (max 0 (r ^ 2 - ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ^ 2)) := rfl

/-- Nonnegativity `0 ≤ euclideanBallHalfChord r q`. -/
theorem euclideanBallHalfChord_nonneg (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    0 ≤ euclideanBallHalfChord r q := Real.sqrt_nonneg _

/-- Upper bound `euclideanBallHalfChord r q ≤ r` for `0 ≤ r`. -/
theorem euclideanBallHalfChord_le {r : ℝ} (hr : 0 ≤ r) (q : Metric.sphere (0 : E) 1 × E) :
    euclideanBallHalfChord r q ≤ r :=
  (Real.sqrt_le_sqrt (max_le (sq_nonneg r) (sub_le_self _ (sq_nonneg _)))).trans_eq
    (Real.sqrt_sq hr)

/-- When `‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r`, `euclideanBallHalfChord r q` simplifies to
`√(r² - ‖orthogonalHyperplaneProj (q.1 : E) q.2‖²)`. -/
theorem euclideanBallHalfChord_eq_sqrt {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) :
    euclideanBallHalfChord r q =
      Real.sqrt (r ^ 2 - ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ^ 2) := by
  rw [euclideanBallHalfChord_apply,
    max_eq_right (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2))]

/-- Squared half-chord identity `euclideanBallHalfChord r q ^ 2 = r ^ 2 - ‖y‖ ^ 2`
when `‖y‖ ≤ r`. -/
theorem euclideanBallHalfChord_sq {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) :
    euclideanBallHalfChord r q ^ 2 =
      r ^ 2 - ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ^ 2 := by
  rw [euclideanBallHalfChord_eq_sqrt hy,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hy 2))]

/-- Strict positivity `0 < euclideanBallHalfChord r q` when
`‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r`. -/
theorem euclideanBallHalfChord_pos {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r) :
    0 < euclideanBallHalfChord r q := by
  rw [euclideanBallHalfChord_eq_sqrt hy.le]
  exact Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero))

/-- For `0 ≤ r`, `0 < euclideanBallHalfChord r q` iff
`‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r`. -/
theorem euclideanBallHalfChord_pos_iff {r : ℝ} (hr : 0 ≤ r) {q : Metric.sphere (0 : E) 1 × E} :
    0 < euclideanBallHalfChord r q ↔ ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r := by
  refine ⟨fun hpos ↦ ?_, euclideanBallHalfChord_pos⟩
  rw [euclideanBallHalfChord_apply, Real.sqrt_pos, lt_max_iff] at hpos
  exact hpos.elim (fun h ↦ False.elim (lt_irrefl 0 h))
    (fun hsub ↦ lt_of_pow_lt_pow_left₀ 2 hr (sub_pos.mp hsub))

/-- Continuity of `q ↦ euclideanBallHalfChord r q`. -/
theorem continuous_euclideanBallHalfChord (r : ℝ) :
    Continuous (euclideanBallHalfChord (E := E) r) :=
  Real.continuous_sqrt.comp
    (continuous_const.max (continuous_const.sub (continuous_slabProj.norm.pow 2)))

/-- Incoming boundary entry point `x_in(v, z) = y(v, z) - L_r(v, z) • v` on `∂B(0, r)`. -/
@[expose] def euclideanBallEntryPoint (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) : E :=
  orthogonalHyperplaneProj (q.1 : E) q.2 - euclideanBallHalfChord r q • (q.1 : E)

/-- Evaluation formula for `euclideanBallEntryPoint`. -/
@[simp, grind =]
theorem euclideanBallEntryPoint_apply (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    euclideanBallEntryPoint r q =
      orthogonalHyperplaneProj (q.1 : E) q.2 -
        euclideanBallHalfChord r q • (q.1 : E) := rfl

/-- Continuity of `q ↦ euclideanBallEntryPoint r q`. -/
theorem continuous_euclideanBallEntryPoint (r : ℝ) :
    Continuous (euclideanBallEntryPoint (E := E) r) :=
  continuous_slabProj.sub
    ((continuous_euclideanBallHalfChord r).smul (continuous_subtype_val.comp continuous_fst))

/-- Straight-line chord geodesic `γ_{v, z}(s) = x_in(v, z) + s • v` across
`Metric.ball (0 : E) r`. -/
@[expose] def euclideanBallChordGeodesic (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) (s : ℝ) : E :=
  euclideanBallEntryPoint r q + s • (q.1 : E)

/-- Evaluation formula for `euclideanBallChordGeodesic`. -/
@[simp, grind =]
theorem euclideanBallChordGeodesic_apply (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) (s : ℝ) :
    euclideanBallChordGeodesic r q s = euclideanBallEntryPoint r q + s • (q.1 : E) := rfl

/-- Centered orthogonal decomposition `γ_{v, z}(s) = y(v, z) + (s - L_r(v, z)) • v`. -/
theorem euclideanBallChordGeodesic_eq_orthogonalHyperplaneProj_add_smul (r : ℝ)
    (q : Metric.sphere (0 : E) 1 × E) (s : ℝ) :
    euclideanBallChordGeodesic r q s =
      orthogonalHyperplaneProj (q.1 : E) q.2 +
        (s - euclideanBallHalfChord r q) • (q.1 : E) := by
  rw [euclideanBallChordGeodesic_apply, euclideanBallEntryPoint_apply, sub_smul]; abel

/-- Joint continuity of `(q, s) ↦ euclideanBallChordGeodesic r q s`. -/
theorem continuous_euclideanBallChordGeodesic (r : ℝ) :
    Continuous (Function.uncurry (euclideanBallChordGeodesic (E := E) r)) :=
  ((continuous_euclideanBallEntryPoint r).comp continuous_fst).add
    (continuous_snd.smul (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))

/-- Chord exit time `τ_r(v, z) = 2 * L_r(v, z)` across `Metric.ball (0 : E) r`. -/
@[expose] def euclideanBallExitTime (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) : ℝ :=
  2 * euclideanBallHalfChord r q

/-- Evaluation formula for `euclideanBallExitTime`. -/
@[simp, grind =]
theorem euclideanBallExitTime_apply (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    euclideanBallExitTime r q = 2 * euclideanBallHalfChord r q := rfl

/-- Nonnegativity `0 ≤ euclideanBallExitTime r q`. -/
theorem euclideanBallExitTime_nonneg (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    0 ≤ euclideanBallExitTime r q := mul_nonneg zero_le_two (euclideanBallHalfChord_nonneg r q)

/-- Strict positivity `0 < euclideanBallExitTime r q` when `‖y(v, z)‖ < r`. -/
theorem euclideanBallExitTime_pos {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r) :
    0 < euclideanBallExitTime r q := mul_pos zero_lt_two (euclideanBallHalfChord_pos hy)

/-- For `0 ≤ r`, `0 < euclideanBallExitTime r q` iff `‖y(v, z)‖ < r`. -/
theorem euclideanBallExitTime_pos_iff {r : ℝ} (hr : 0 ≤ r) {q : Metric.sphere (0 : E) 1 × E} :
    0 < euclideanBallExitTime r q ↔ ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r :=
  (mul_pos_iff_of_pos_left zero_lt_two).trans (euclideanBallHalfChord_pos_iff hr)

/-- Continuity of `q ↦ euclideanBallExitTime r q`. -/
theorem continuous_euclideanBallExitTime (r : ℝ) : Continuous (euclideanBallExitTime (E := E) r) :=
  continuous_const.mul (continuous_euclideanBallHalfChord r)

/-- The **unit-thickness open transverse slab**
`C_r = {(v, z) ∈ S(E) × E | 0 < ⟪z, v⟫_ℝ < 1 ∧ ‖y(v, z)‖ < r}` parametrizing oriented chords of
`Metric.ball (0 : E) r`. -/
@[expose] def euclideanBallSlabSet (r : ℝ) : Set (Metric.sphere (0 : E) 1 × E) :=
  {q | 0 < ⟪q.2, (q.1 : E)⟫_ℝ ∧ ⟪q.2, (q.1 : E)⟫_ℝ < 1 ∧
    ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r}

/-- Definitional formula for `euclideanBallSlabSet`. -/
theorem euclideanBallSlabSet_def (r : ℝ) :
    euclideanBallSlabSet (E := E) r =
      {q | 0 < ⟪q.2, (q.1 : E)⟫_ℝ ∧ ⟪q.2, (q.1 : E)⟫_ℝ < 1 ∧
        ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r} := rfl

@[grind =] theorem mem_euclideanBallSlabSet_iff {r : ℝ} {q : Metric.sphere (0 : E) 1 × E} :
    q ∈ euclideanBallSlabSet r ↔
      0 < ⟪q.2, (q.1 : E)⟫_ℝ ∧ ⟪q.2, (q.1 : E)⟫_ℝ < 1 ∧
        ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r := Iff.rfl

/-- Openness of `euclideanBallSlabSet r` in `Metric.sphere (0 : E) 1 × E`. -/
theorem isOpen_euclideanBallSlabSet (r : ℝ) :
    IsOpen (euclideanBallSlabSet (E := E) r) := by
  have hinner : Continuous (fun q : Metric.sphere (0 : E) 1 × E ↦ ⟪q.2, (q.1 : E)⟫_ℝ) :=
    continuous_snd.inner (continuous_subtype_val.comp continuous_fst)
  exact (isOpen_lt continuous_const hinner).inter ((isOpen_lt hinner continuous_const).inter
    (isOpen_lt continuous_slabProj.norm continuous_const))

/-! ### Endpoint and Interior Chord Geometry -/

/-- Pythagorean norm-squared identity along a chord: when
`‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r`,
`‖euclideanBallChordGeodesic r q s‖ ^ 2 = r ^ 2 + s * (s - euclideanBallExitTime r q)`. -/
theorem norm_euclideanBallChordGeodesic_sq {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) (s : ℝ) :
    ‖euclideanBallChordGeodesic r q s‖ ^ 2 = r ^ 2 + s * (s - euclideanBallExitTime r q) := by
  have hv : ‖(q.1 : E)‖ = 1 := norm_eq_of_mem_sphere q.1
  let y : (ℝ ∙ (q.1 : E))ᗮ :=
    ⟨orthogonalHyperplaneProj (q.1 : E) q.2,
      orthogonalHyperplaneProj_mem_orthogonal hv q.2⟩
  rw [euclideanBallChordGeodesic_eq_orthogonalHyperplaneProj_add_smul]
  have hpyth := TauCeti.norm_add_smul_sq (q.1 : E) hv y (s - euclideanBallHalfChord r q)
  change ‖(y : E) + (s - euclideanBallHalfChord r q) • (q.1 : E)‖ ^ 2 = _
  rw [hpyth, ← Submodule.norm_coe, euclideanBallExitTime_apply]
  have hLsq := euclideanBallHalfChord_sq hy
  change ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ^ 2 +
    (s - euclideanBallHalfChord r q) ^ 2 = _
  linarith

/-- When `‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r`, `euclideanBallEntryPoint r q` lies on
`Metric.sphere 0 r`. -/
theorem euclideanBallEntryPoint_mem_sphere {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) :
    euclideanBallEntryPoint r q ∈ Metric.sphere (0 : E) r := by
  have hsq := norm_euclideanBallChordGeodesic_sq hy 0
  rw [euclideanBallChordGeodesic_apply, zero_smul, add_zero, zero_mul, add_zero] at hsq
  rw [Metric.mem_sphere, dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hy)).mp hsq

/-- Initial chord position `euclideanBallChordGeodesic r q 0` lies on `Metric.sphere 0 r` when
`‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r`. -/
theorem euclideanBallChordGeodesic_zero_mem_sphere {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) :
    euclideanBallChordGeodesic r q 0 ∈ Metric.sphere (0 : E) r := by
  rw [euclideanBallChordGeodesic_apply, zero_smul, add_zero]
  exact euclideanBallEntryPoint_mem_sphere hy

/-- Outgoing endpoint formula `γ_{v, z}(τ_r(v, z)) = y(v, z) + L_r(v, z) • v`. -/
theorem euclideanBallChordGeodesic_exitTime (r : ℝ) (q : Metric.sphere (0 : E) 1 × E) :
    euclideanBallChordGeodesic r q (euclideanBallExitTime r q) =
      orthogonalHyperplaneProj (q.1 : E) q.2 +
        euclideanBallHalfChord r q • (q.1 : E) := by
  rw [euclideanBallChordGeodesic_eq_orthogonalHyperplaneProj_add_smul,
    euclideanBallExitTime_apply,
    show 2 * euclideanBallHalfChord r q - euclideanBallHalfChord r q =
      euclideanBallHalfChord r q by ring]

/-- Outgoing chord endpoint `euclideanBallChordGeodesic r q (euclideanBallExitTime r q)` lies on
`Metric.sphere 0 r` when `‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r`. -/
theorem euclideanBallChordGeodesic_exitTime_mem_sphere {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ ≤ r) :
    euclideanBallChordGeodesic r q (euclideanBallExitTime r q) ∈ Metric.sphere (0 : E) r := by
  have hsq := norm_euclideanBallChordGeodesic_sq hy (euclideanBallExitTime r q)
  rw [sub_self, mul_zero, add_zero] at hsq
  rw [Metric.mem_sphere, dist_zero_right]
  exact (sq_eq_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hy)).mp hsq

/-- Every interior chord point `euclideanBallChordGeodesic r q s` for
`s ∈ Ioo 0 (euclideanBallExitTime r q)` lies strictly inside `Metric.ball 0 r` when
`‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r`. -/
theorem euclideanBallChordGeodesic_mem_ball {r : ℝ} {q : Metric.sphere (0 : E) 1 × E}
    (hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r) {s : ℝ}
    (hs : s ∈ Ioo 0 (euclideanBallExitTime r q)) :
    euclideanBallChordGeodesic r q s ∈ Metric.ball (0 : E) r := by
  have hsq := norm_euclideanBallChordGeodesic_sq hy.le s
  have hneg := mul_neg_of_pos_of_neg hs.1 (sub_neg.mpr hs.2)
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 ((norm_nonneg _).trans hy.le) (by linarith)

private lemma continuous_totalSpaceMk_model_space {X : Type*} [TopologicalSpace X]
    {α β : X → E} (hα : Continuous α) (hβ : Continuous β) :
    Continuous (fun x : X ↦
      (⟨α x, (NormedSpace.fromTangentSpace (α x)).symm (β x)⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hα.continuousAt, ?_⟩
  have htriv : (fun x : X ↦ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (α x₀)
      ⟨α x, (NormedSpace.fromTangentSpace (α x)).symm (β x)⟩).2) = β := by ext x; simp; rfl
  rw [htriv]; exact hβ.continuousAt

private lemma orthogonalHyperplaneProj_add_smul_orthogonal (v : Metric.sphere (0 : E) 1)
    (y : (ℝ ∙ (v : E))ᗮ) (u : ℝ) :
    orthogonalHyperplaneProj (v : E) ((y : E) + u • (v : E)) = (y : E) := by
  rw [orthogonalHyperplaneProj_add_smul (norm_eq_of_mem_sphere v) (y : E) u,
    orthogonalHyperplaneProj_eq_self_of_mem_orthogonal y.2]

private lemma slab_coord_iff (r : ℝ) (v : Metric.sphere (0 : E) 1) (y : (ℝ ∙ (v : E))ᗮ) (u : ℝ) :
    (v, (y : E) + u • (v : E)) ∈ euclideanBallSlabSet r ↔ u ∈ Ioo (0 : ℝ) 1 ∧ ‖(y : E)‖ < r := by
  have hinner : ⟪(y : E) + u • (v : E), (v : E)⟫_ℝ = u :=
    (real_inner_comm _ _).trans (TauCeti.inner_add_smul (v : E) (norm_eq_of_mem_sphere v) y u)
  rw [mem_euclideanBallSlabSet_iff, hinner, orthogonalHyperplaneProj_add_smul_orthogonal v y u,
    mem_Ioo, and_assoc]

private lemma mem_ball_add_smul_iff {r : ℝ} (v : Metric.sphere (0 : E) 1) (y : (ℝ ∙ (v : E))ᗮ)
    (hy : ‖(y : E)‖ < r) (t : ℝ) :
    (y : E) + t • (v : E) ∈ Metric.ball (0 : E) r ↔
      t ∈ Ioo (-Real.sqrt (r ^ 2 - ‖(y : E)‖ ^ 2)) (Real.sqrt (r ^ 2 - ‖(y : E)‖ ^ 2)) := by
  have hsub_pos : 0 < r ^ 2 - ‖(y : E)‖ ^ 2 :=
    sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero)
  have hpyth := TauCeti.norm_add_smul_sq (v : E) (norm_eq_of_mem_sphere v) y t
  rw [← Submodule.norm_coe] at hpyth
  rw [Metric.mem_ball, dist_zero_right, mem_Ioo, ← abs_lt]
  constructor
  · intro hlt
    have hsq := pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero
    have htsq : |t| ^ 2 < Real.sqrt (r ^ 2 - ‖(y : E)‖ ^ 2) ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hsub_pos.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) htsq
  · intro hlt
    have h1 := pow_lt_pow_left₀ hlt (abs_nonneg t) two_ne_zero
    rw [sq_abs, Real.sq_sqrt hsub_pos.le] at h1
    exact lt_of_pow_lt_pow_left₀ 2 ((norm_nonneg _).trans hy.le) (by linarith)

private lemma not_mem_ball_add_smul_of_le {r : ℝ} (v : Metric.sphere (0 : E) 1)
    {y : (ℝ ∙ (v : E))ᗮ} (hy : r ≤ ‖(y : E)‖) (t : ℝ) :
    (y : E) + t • (v : E) ∉ Metric.ball (0 : E) r := by
  rw [Metric.mem_ball, dist_zero_right, not_lt]
  rcases lt_or_ge r 0 with hr_neg | hr_nonneg
  · exact hr_neg.le.trans (norm_nonneg _)
  · have hpyth := TauCeti.norm_add_smul_sq (v : E) (norm_eq_of_mem_sphere v) y t
    rw [← Submodule.norm_coe] at hpyth
    have hy_sq : r ^ 2 ≤ ‖(y : E)‖ ^ 2 := pow_le_pow_left₀ hr_nonneg hy 2
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith [sq_nonneg t])

private lemma mem_Ioo_two_mul_iff_sub (L s : ℝ) :
    s ∈ Ioo 0 (2 * L) ↔ s - L ∈ Ioo (-L) L := by
  simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith

/-- Outside the transverse ball (`r ≤ ‖(y : E)‖`), the parallel line X-ray projection of a source
supported on `Metric.ball (0 : E) r` vanishes identically. -/
theorem parallelXRayProj_indicator_ball_of_le {r : ℝ} (v : Metric.sphere (0 : E) 1)
    (S : E → ℝ) {y : (ℝ ∙ (v : E))ᗮ} (hy : r ≤ ‖(y : E)‖) :
    parallelXRayProj (v : E) ((Metric.ball (0 : E) r).indicator S) y = 0 := by
  rw [parallelXRayProj_apply,
    show (fun t : ℝ ↦ ((Metric.ball (0 : E) r).indicator S) ((y : E) + t • (v : E))) =
      fun _ ↦ 0 from funext fun t ↦ indicator_of_notMem (not_mem_ball_add_smul_of_le v hy t) S,
    integral_zero]

end ChordParametrization

/-! ### Canonical Euclidean Ball Ray Bundle and Santaló Validity -/

section RayBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `euclideanBallSlabSet r` in `Metric.sphere (0 : E) 1 × E`. -/
theorem measurableSet_euclideanBallSlabSet (r : ℝ) :
    MeasurableSet (euclideanBallSlabSet (E := E) r) :=
  (isOpen_euclideanBallSlabSet r).measurableSet

/-- The **canonical Euclidean ball geodesic ray bundle** over `Metric.ball (0 : E) r`,
parametrized by `Metric.sphere (0 : E) 1 × E` with inward measure restricted to the unit-thickness
transverse slab `euclideanBallSlabSet r`. -/
@[expose] def euclideanBallRayBundle (r : ℝ) :
    GeodesicRayBundle 𝓘(ℝ, E) E (Metric.sphere (0 : E) 1 × E) where
  domain := euclideanBallDomain 0 r
  baseMeasure := (volume : Measure E).restrict (Metric.ball 0 r)
  inwardMeasure :=
    ((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)).restrict
      (euclideanBallSlabSet r)
  inwardRay := fun q ↦
    ⟨euclideanBallEntryPoint r q,
      (NormedSpace.fromTangentSpace (euclideanBallEntryPoint r q)).symm (q.1 : E)⟩
  geodesic := euclideanBallChordGeodesic r
  exitTime := euclideanBallExitTime r

/-- Definitional formula for `euclideanBallRayBundle`. -/
theorem euclideanBallRayBundle_def (r : ℝ) :
    euclideanBallRayBundle (E := E) r =
      ⟨euclideanBallDomain 0 r, (volume : Measure E).restrict (Metric.ball 0 r),
        ((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)).restrict
          (euclideanBallSlabSet r),
        fun q ↦ ⟨euclideanBallEntryPoint r q,
          (NormedSpace.fromTangentSpace (euclideanBallEntryPoint r q)).symm (q.1 : E)⟩,
        euclideanBallChordGeodesic r, euclideanBallExitTime r⟩ := rfl

@[simp, grind =] theorem euclideanBallRayBundle_domain (r : ℝ) :
    (euclideanBallRayBundle (E := E) r).domain = euclideanBallDomain 0 r := rfl

@[simp, grind =] theorem euclideanBallRayBundle_baseMeasure (r : ℝ) :
    (euclideanBallRayBundle (E := E) r).baseMeasure =
      (volume : Measure E).restrict (Metric.ball 0 r) := rfl

@[simp, grind =] theorem euclideanBallRayBundle_inwardMeasure (r : ℝ) :
    (euclideanBallRayBundle (E := E) r).inwardMeasure =
      ((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)).restrict
        (euclideanBallSlabSet r) := rfl

@[simp, grind =] theorem euclideanBallRayBundle_inwardRay (r : ℝ)
    (q : Metric.sphere (0 : E) 1 × E) :
    (euclideanBallRayBundle (E := E) r).inwardRay q =
      ⟨euclideanBallEntryPoint r q,
        (NormedSpace.fromTangentSpace (euclideanBallEntryPoint r q)).symm (q.1 : E)⟩ := rfl

@[simp, grind =] theorem euclideanBallRayBundle_geodesic (r : ℝ) :
    (euclideanBallRayBundle (E := E) r).geodesic = euclideanBallChordGeodesic r := rfl

@[simp, grind =] theorem euclideanBallRayBundle_exitTime (r : ℝ) :
    (euclideanBallRayBundle (E := E) r).exitTime = euclideanBallExitTime r := rfl

private lemma exists_slab_preimage_of_mem_inwardBoundarySet {r : ℝ} (hr : 0 < r)
    {z : TangentBundle 𝓘(ℝ, E) E}
    (hz : z ∈ (euclideanBallDomain (0 : E) r).inwardBoundarySet 𝓘(ℝ, E)) :
    ∃ q₀ ∈ euclideanBallSlabSet (E := E) r,
      (euclideanBallRayBundle (E := E) r).inwardRay q₀ = z := by
  rw [RiemannianBoundaryDomain.mem_inwardBoundarySet_iff,
    euclideanBallDomain_boundarySet 0 hr.ne', euclideanBallDomain_definingFun,
    mvfderiv_shiftedNormSq_apply, sub_zero] at hz
  obtain ⟨hx₀_sph, hw₀_norm, hderiv_neg⟩ := hz
  have hx₀_norm : ‖z.proj‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx₀_sph
  let v₀ : E := NormedSpace.fromTangentSpace z.proj z.2
  have hv₀_norm : ‖v₀‖ = 1 := by dsimp only [v₀]; rwa [← norm_tangentSpace_vectorSpace]
  have hinner_neg : ⟪z.proj, v₀⟫_ℝ < 0 := by linarith
  let u₀ : Metric.sphere (0 : E) 1 := ⟨v₀, mem_sphere_zero_iff_norm.mpr hv₀_norm⟩
  let y₀ : (ℝ ∙ (u₀ : E))ᗮ :=
    ⟨orthogonalHyperplaneProj v₀ z.proj,
      orthogonalHyperplaneProj_mem_orthogonal hv₀_norm z.proj⟩
  let q₀ : Metric.sphere (0 : E) 1 × E := (u₀, (y₀ : E) + (2⁻¹ : ℝ) • v₀)
  have hq₀_proj : orthogonalHyperplaneProj (q₀.1 : E) q₀.2 = (y₀ : E) :=
    orthogonalHyperplaneProj_add_smul_orthogonal u₀ y₀ (2⁻¹ : ℝ)
  have hpyth : ‖(y₀ : E)‖ ^ 2 + ⟪z.proj, v₀⟫_ℝ ^ 2 = r ^ 2 := by
    change ‖orthogonalHyperplaneProj v₀ z.proj‖ ^ 2 + ⟪z.proj, v₀⟫_ℝ ^ 2 = r ^ 2
    rw [norm_sq_orthogonalHyperplaneProj_add_sq_inner hv₀_norm z.proj, hx₀_norm]
  have hy₀_lt : ‖(y₀ : E)‖ < r :=
    lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith [sq_pos_of_neg hinner_neg])
  have hL : euclideanBallHalfChord r q₀ = -⟪z.proj, v₀⟫_ℝ := by
    rw [euclideanBallHalfChord_eq_sqrt ((congrArg norm hq₀_proj).trans_le hy₀_lt.le), hq₀_proj,
      show r ^ 2 - ‖(y₀ : E)‖ ^ 2 = ⟪z.proj, v₀⟫_ℝ ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_neg hinner_neg]
  have hentry : euclideanBallEntryPoint r q₀ = z.proj := by
    rw [euclideanBallEntryPoint_apply, hq₀_proj, hL]
    change orthogonalHyperplaneProj v₀ z.proj - (-⟪z.proj, v₀⟫_ℝ) • v₀ = z.proj
    rw [orthogonalHyperplaneProj_apply, neg_smul, sub_neg_eq_add, sub_add_cancel]
  refine ⟨q₀, (slab_coord_iff r u₀ y₀ (2⁻¹ : ℝ)).mpr ⟨⟨by norm_num, by norm_num⟩, hy₀_lt⟩, ?_⟩
  rw [euclideanBallRayBundle_inwardRay]
  have heq := congrArg (fun x : E ↦
    (⟨x, (NormedSpace.fromTangentSpace x).symm v₀⟩ : TangentBundle 𝓘(ℝ, E) E)) hentry
  dsimp only [q₀, u₀] at heq ⊢
  rw [heq, (NormedSpace.fromTangentSpace z.proj).symm_apply_apply z.2]

/-- **Boundary-to-boundary validity of `euclideanBallRayBundle r`** for every `0 < r`. -/
theorem isBoundaryGeodesicRayBundle_euclideanBallRayBundle {r : ℝ} (hr : 0 < r) :
    IsBoundaryGeodesicRayBundle (euclideanBallRayBundle (E := E) r) := by
  rw [isBoundaryGeodesicRayBundle_iff]
  have hact_open : IsOpen (euclideanBallRayBundle (E := E) r).activeInwardSet := by
    rw [GeodesicRayBundle.activeInwardSet_def, euclideanBallRayBundle_exitTime]
    exact isOpen_lt continuous_const (continuous_euclideanBallExitTime r)
  refine ⟨hact_open.measurableSet, ?_, (continuous_euclideanBallChordGeodesic r).measurable,
    (continuous_euclideanBallExitTime r).measurable, ?_⟩
  · intro z hz
    rw [euclideanBallRayBundle_domain] at hz
    obtain ⟨q₀, hq₀_slab, hq₀_ray⟩ := exists_slab_preimage_of_mem_inwardBoundarySet hr hz
    refine ⟨q₀, ?_, hq₀_ray⟩
    rw [GeodesicRayBundle.mem_activeInwardSet_iff, euclideanBallRayBundle_exitTime]
    exact euclideanBallExitTime_pos hq₀_slab.2.2
  · intro q hq
    rw [GeodesicRayBundle.mem_activeInwardSet_iff, euclideanBallRayBundle_exitTime] at hq
    have hy : ‖orthogonalHyperplaneProj (q.1 : E) q.2‖ < r :=
      (euclideanBallExitTime_pos_iff hr.le).mp hq
    refine ⟨hq, ?_, ?_, ?_, ?_⟩
    · rw [euclideanBallRayBundle_geodesic, euclideanBallRayBundle_exitTime,
        euclideanBallRayBundle_inwardRay]
      have hall := isGeodesicCurve_add_smul (euclideanBallEntryPoint r q) (q.1 : E)
      have hmd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
          (euclideanBallChordGeodesic r q) univ 0 :=
        ((isGeodesicCurveOn_univ (I := 𝓘(ℝ, E))).mpr hall).mdifferentiableOn 0 trivial
      have hvel : curveVelocityWithin 𝓘(ℝ, E) (euclideanBallChordGeodesic r q)
          (Icc 0 (euclideanBallExitTime r q)) 0 =
          (NormedSpace.fromTangentSpace (euclideanBallChordGeodesic r q 0)).symm (q.1 : E) := by
        rw [curveVelocityWithin_subset (subset_univ _)
          (uniqueDiffOn_Icc hq 0 (left_mem_Icc.mpr hq.le)) hmd, curveVelocityWithin_univ]
        apply (NormedSpace.fromTangentSpace (euclideanBallChordGeodesic r q 0)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact fromTangentSpace_curveVelocity_add_smul (euclideanBallEntryPoint r q) (q.1 : E) 0
      rw [hvel]
      exact congrArg (fun x : E ↦
        (⟨x, (NormedSpace.fromTangentSpace x).symm (q.1 : E)⟩ : TangentBundle 𝓘(ℝ, E) E))
        (by simp : euclideanBallChordGeodesic r q 0 = euclideanBallEntryPoint r q)
    · rw [euclideanBallRayBundle_geodesic, euclideanBallRayBundle_exitTime]
      exact isUnitSpeedGeodesicOn_add_smul_Icc (euclideanBallEntryPoint r q)
        (norm_eq_of_mem_sphere q.1) hq
    · exact fun s hs ↦ euclideanBallChordGeodesic_mem_ball hy hs
    · rw [euclideanBallRayBundle_domain, euclideanBallDomain_boundarySet 0 hr.ne']
      exact euclideanBallChordGeodesic_exitTime_mem_sphere hy.le

private lemma slab_line_lintegral_eq {r : ℝ} {G : E × E → ℝ≥0∞} (hG : Measurable G)
    {H : Metric.sphere (0 : E) 1 × E → ℝ≥0∞} (hH_meas : Measurable H)
    (hH_def : ∀ q, H q = ∫⁻ s in Ioc 0 (euclideanBallExitTime r q),
      G (euclideanBallChordGeodesic r q s, (q.1 : E)))
    (v : Metric.sphere (0 : E) 1) :
    (∫⁻ z : E, (euclideanBallSlabSet r).indicator H (v, z) ∂(volume : Measure E)) =
      ∫⁻ x in Metric.ball (0 : E) r, G (x, (v : E)) ∂(volume : Measure E) := by
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hz_meas : Measurable (fun z : E ↦ (euclideanBallSlabSet r).indicator H (v, z)) :=
    (hH_meas.indicator (measurableSet_euclideanBallSlabSet r)).comp
      (measurable_const.prodMk measurable_id)
  have hx_meas : Measurable (fun x : E ↦
      (Metric.ball (0 : E) r).indicator (fun p ↦ G (p, (v : E))) x) :=
    (hG.comp (measurable_id.prodMk measurable_const)).indicator measurableSet_ball
  rw [TauCeti.lintegral_eq_lintegral_lintegral_line (v : E) hv hz_meas.aemeasurable,
    ← lintegral_indicator measurableSet_ball,
    TauCeti.lintegral_eq_lintegral_lintegral_line (v : E) hv hx_meas.aemeasurable]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : ‖(y : E)‖ < r
  · let L := Real.sqrt (r ^ 2 - ‖(y : E)‖ ^ 2)
    let c : ℝ≥0∞ := ∫⁻ s in Ioc 0 (2 * L), G ((y : E) + (s - L) • (v : E), (v : E))
    have hu_eq : (fun u : ℝ ↦ (euclideanBallSlabSet r).indicator H (v, (y : E) + u • (v : E))) =
        (Ioo (0 : ℝ) 1).indicator (fun _ ↦ c) := by
      ext u
      by_cases hu : u ∈ Ioo (0 : ℝ) 1
      · have hmem := (slab_coord_iff r v y u).mpr ⟨hu, hy⟩
        rw [indicator_of_mem hmem, indicator_of_mem hu, hH_def]
        dsimp only [c]
        have hproj := orthogonalHyperplaneProj_add_smul_orthogonal v y u
        have hL_eq : euclideanBallHalfChord r (v, (y : E) + u • (v : E)) = L := by
          rw [euclideanBallHalfChord_eq_sqrt ((congrArg norm hproj).trans_le hy.le), hproj]
        rw [euclideanBallExitTime_apply, hL_eq]
        refine lintegral_congr fun s ↦ ?_
        rw [euclideanBallChordGeodesic_eq_orthogonalHyperplaneProj_add_smul, hproj, hL_eq]
      · exact (indicator_of_notMem (fun hm ↦ hu ((slab_coord_iff r v y u).mp hm).1) _).trans
          (indicator_of_notMem hu _).symm
    rw [hu_eq, lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
      sub_zero, ENNReal.ofReal_one, mul_one]
    dsimp only [c]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 2 * L)),
      ← lintegral_indicator measurableSet_Ioo]
    let gLine : ℝ → ℝ≥0∞ := (Ioo (-L) L).indicator fun t ↦ G ((y : E) + t • (v : E), (v : E))
    have hshift : (fun s : ℝ ↦ (Ioo 0 (2 * L)).indicator
        (fun s ↦ G ((y : E) + (s - L) • (v : E), (v : E))) s) = fun s ↦ gLine (s - L) := by
      ext s; by_cases hs : s ∈ Ioo 0 (2 * L)
      · simp [gLine, hs, (mem_Ioo_two_mul_iff_sub L s).mp hs]
      · simp [gLine, hs, mt (mem_Ioo_two_mul_iff_sub L s).mpr hs]
    rw [hshift, lintegral_sub_right_eq_self gLine L]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo (-L) L
    · simp [gLine, ht, (mem_ball_add_smul_iff v y hy t).mpr ht]
    · simp [gLine, ht, mt (mem_ball_add_smul_iff v y hy t).mp ht]
  · have hlhs0 : (fun u : ℝ ↦
        (euclideanBallSlabSet r).indicator H (v, (y : E) + u • (v : E))) = 0 :=
      funext fun u ↦ indicator_of_notMem (fun hm ↦ hy ((slab_coord_iff r v y u).mp hm).2) _
    have hrhs0 : (fun t : ℝ ↦ (Metric.ball (0 : E) r).indicator
        (fun p ↦ G (p, (v : E))) ((y : E) + t • (v : E))) = 0 :=
      funext fun t ↦ indicator_of_notMem (not_mem_ball_add_smul_of_le v (not_lt.mp hy) t) _
    rw [hlhs0, hrhs0]

private lemma santalo_lintegral_euclideanBallRayBundle {r : ℝ}
    {F : TangentBundle 𝓘(ℝ, E) E → ℝ≥0∞}
    (hF : Measurable[borel (TangentBundle 𝓘(ℝ, E) E)] F) :
    ∫⁻ q, (∫⁻ s in Ioc 0 ((euclideanBallRayBundle (E := E) r).exitTime q),
      F ⟨(euclideanBallRayBundle (E := E) r).geodesic q s,
        curveVelocity 𝓘(ℝ, E) ((euclideanBallRayBundle (E := E) r).geodesic q) s⟩)
      ∂(euclideanBallRayBundle (E := E) r).inwardMeasure =
      liouvilleLIntegral 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) F := by
  let Φ : E × E → TangentBundle 𝓘(ℝ, E) E :=
    fun p ↦ ⟨p.1, (NormedSpace.fromTangentSpace p.1).symm p.2⟩
  have hΦ_cont : Continuous Φ :=
    continuous_totalSpaceMk_model_space continuous_fst continuous_snd
  have hms : (inferInstance : MeasurableSpace (E × E)) = borel (E × E) := BorelSpace.measurable_eq
  let G : E × E → ℝ≥0∞ := fun p ↦ F (Φ p)
  have hG : Measurable G := by
    change @Measurable (E × E) ℝ≥0∞ (inferInstance : MeasurableSpace (E × E)) _ (F ∘ Φ)
    rw [hms]; exact hF.comp hΦ_cont.borel_measurable
  let H : Metric.sphere (0 : E) 1 × E → ℝ≥0∞ := fun q ↦
    ∫⁻ s in Ioc 0 (euclideanBallExitTime r q),
      G (euclideanBallChordGeodesic r q s, (q.1 : E))
  have hH_meas : Measurable H := by
    let S_set : Set ((Metric.sphere (0 : E) 1 × E) × ℝ) :=
      {p | p.2 ∈ Ioc 0 (euclideanBallExitTime r p.1)}
    have hset : MeasurableSet S_set := (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd
        ((continuous_euclideanBallExitTime r).measurable.comp measurable_fst))
    have hjoint : Measurable (Function.uncurry fun q s ↦ S_set.indicator
        (fun p : (Metric.sphere (0 : E) 1 × E) × ℝ ↦
          G (euclideanBallChordGeodesic r p.1 p.2, (p.1.1 : E))) (q, s)) :=
      (hG.comp ((continuous_euclideanBallChordGeodesic r).measurable.prodMk
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).measurable)).indicator
        hset
    have hcongr : H = fun q ↦ ∫⁻ s : ℝ, S_set.indicator
        (fun p ↦ G (euclideanBallChordGeodesic r p.1 p.2, (p.1.1 : E))) (q, s) := by
      funext q; dsimp only [H]; rw [← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Ioc 0 (euclideanBallExitTime r q)
      · have hs' : (q, s) ∈ S_set := hs; rw [indicator_of_mem hs, indicator_of_mem hs']
      · have hs' : (q, s) ∉ S_set := hs; rw [indicator_of_notMem hs, indicator_of_notMem hs']
    rw [hcongr]; exact hjoint.lintegral_prod_right
  have hlhs_eq : (∫⁻ q, (∫⁻ s in Ioc 0 ((euclideanBallRayBundle (E := E) r).exitTime q),
      F ⟨(euclideanBallRayBundle (E := E) r).geodesic q s,
        curveVelocity 𝓘(ℝ, E) ((euclideanBallRayBundle (E := E) r).geodesic q) s⟩)
      ∂(euclideanBallRayBundle (E := E) r).inwardMeasure) =
      ∫⁻ q, (euclideanBallSlabSet r).indicator H q
        ∂((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)) := by
    rw [euclideanBallRayBundle_inwardMeasure,
      ← lintegral_indicator (measurableSet_euclideanBallSlabSet r)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ euclideanBallSlabSet r
    · rw [indicator_of_mem hq, indicator_of_mem hq, euclideanBallRayBundle_exitTime,
        euclideanBallRayBundle_geodesic]
      refine lintegral_congr fun s ↦ ?_
      have hvel : curveVelocity 𝓘(ℝ, E) (euclideanBallChordGeodesic r q) s =
          (NormedSpace.fromTangentSpace (euclideanBallChordGeodesic r q s)).symm (q.1 : E) := by
        apply (NormedSpace.fromTangentSpace (euclideanBallChordGeodesic r q s)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact fromTangentSpace_curveVelocity_add_smul (euclideanBallEntryPoint r q) (q.1 : E) s
      rw [hvel]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  rw [hlhs_eq,
    lintegral_prod _ (hH_meas.indicator (measurableSet_euclideanBallSlabSet r)).aemeasurable,
    lintegral_congr (slab_line_lintegral_eq hG hH_meas fun _ ↦ rfl)]
  have hf_meas : Measurable (Function.uncurry
      fun (v : Metric.sphere (0 : E) 1) (x : E) ↦ G (x, (v : E))) :=
    hG.comp (measurable_snd.prodMk (continuous_subtype_val.measurable.comp measurable_fst))
  rw [lintegral_lintegral_swap hf_meas.aemeasurable, liouvilleLIntegral_def,
    euclideanBallRayBundle_baseMeasure]
  exact lintegral_congr fun x ↦ (riemannianSphereFiberLIntegral_model_space F x).symm

/-- **Santaló geodesic ray bundle validity on Euclidean balls.** In dimension
`2 ≤ Module.finrank ℝ E` and for every `0 < r`, `euclideanBallRayBundle r` is a Santaló geodesic
ray bundle over `(Metric.ball (0 : E) r, g)`. -/
theorem isSantaloRayBundle_euclideanBallRayBundle (hdim : 2 ≤ Module.finrank ℝ E)
    {r : ℝ} (hr : 0 < r) :
    IsSantaloRayBundle (euclideanBallRayBundle (E := E) r) := by
  have hdom := isStrictConvexBoundaryDomain_euclideanBallDomain (E := E) hdim 0 hr
  have hbdy := isBoundaryGeodesicRayBundle_euclideanBallRayBundle (E := E) hr
  rw [isSantaloRayBundle_iff]
  refine ⟨hdom, hdom.isNonTrappingDomain_euclidean, hbdy, ?_, ?_, ?_, ?_,
    fun _ hF ↦ santalo_lintegral_euclideanBallRayBundle hF⟩
  · rw [euclideanBallRayBundle_baseMeasure, euclideanBallRayBundle_domain,
      euclideanBallDomain_interiorSet]
    exact congrArg (fun μ : Measure E ↦ μ.restrict (Metric.ball 0 r))
      riemannianVolume_vectorSpace_eq_volume.symm
  · rw [euclideanBallRayBundle_inwardMeasure]
    have hsub : euclideanBallSlabSet (E := E) r ⊆
        (univ : Set (Metric.sphere (0 : E) 1)) ×ˢ Metric.ball (0 : E) (r + 1) := fun q hq ↦ by
      rw [mem_euclideanBallSlabSet_iff] at hq
      refine ⟨mem_univ q.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hpyth := norm_sq_orthogonalHyperplaneProj_add_sq_inner
        (norm_eq_of_mem_sphere q.1) q.2
      have h1 : ⟪q.2, (q.1 : E)⟫_ℝ ^ 2 < 1 := by nlinarith [hq.1, hq.2.1]
      have h2 := pow_lt_pow_left₀ hq.2.2 (norm_nonneg _) two_ne_zero
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith)
    have hlt : ((Measure.toSphere (volume : Measure E)).prod (volume : Measure E))
        (euclideanBallSlabSet r) < ⊤ :=
      (measure_mono hsub).trans_lt (by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_ball_lt_top)
    have _ : Fact (((Measure.toSphere (volume : Measure E)).prod (volume : Measure E))
        (euclideanBallSlabSet r) < ⊤) := ⟨hlt⟩
    infer_instance
  · rw [euclideanBallRayBundle_inwardMeasure,
      Measure.restrict_apply hbdy.measurableSet_activeInwardSet.compl]
    have hemp : (euclideanBallRayBundle (E := E) r).activeInwardSetᶜ ∩
        euclideanBallSlabSet r = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun q ⟨hq_not, hq_slab⟩ ↦ hq_not (by
        rw [GeodesicRayBundle.mem_activeInwardSet_iff, euclideanBallRayBundle_exitTime]
        exact euclideanBallExitTime_pos hq_slab.2.2)
    rw [hemp, measure_empty]
  · intro W hW hne
    obtain ⟨z₀, hz₀W, hz₀_in⟩ := hne
    rw [euclideanBallRayBundle_domain] at hz₀_in
    obtain ⟨q₀, hq₀_slab, hq₀_ray⟩ := exists_slab_preimage_of_mem_inwardBoundarySet hr hz₀_in
    have hray_cont : Continuous (euclideanBallRayBundle (E := E) r).inwardRay :=
      continuous_totalSpaceMk_model_space (continuous_euclideanBallEntryPoint r)
        (continuous_subtype_val.comp continuous_fst)
    let A := (euclideanBallRayBundle (E := E) r).inwardRay ⁻¹' W ∩ euclideanBallSlabSet r
    have hA_open : IsOpen A := (hW.preimage hray_cont).inter (isOpen_euclideanBallSlabSet r)
    have hq₀A : q₀ ∈ A :=
      ⟨show q₀ ∈ (euclideanBallRayBundle (E := E) r).inwardRay ⁻¹' W by
        rw [mem_preimage, hq₀_ray]; exact hz₀W, hq₀_slab⟩
    refine ⟨A, hA_open.measurableSet, fun q hq ↦ ⟨hq.1, ?_⟩, ?_⟩
    · rw [GeodesicRayBundle.mem_activeInwardSet_iff, euclideanBallRayBundle_exitTime]
      exact euclideanBallExitTime_pos hq.2.2.2
    · rw [euclideanBallRayBundle_inwardMeasure, Measure.restrict_apply hA_open.measurableSet,
        inter_eq_left.mpr inter_subset_right]
      have _ : Nontrivial E :=
        Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
      exact hA_open.measure_pos _ ⟨q₀, hq₀A⟩

/-! ### Unattenuated Euclidean Ball X-Ray Injectivity and Uniqueness -/

/-- Inside the transverse ball (`‖(y : E)‖ < r`), the parallel line X-ray projection of
`(Metric.ball (0 : E) r).indicator S` at `y` equals the unattenuated Euclidean ball X-ray transform
of `S` at `(v, (y : E) + u • (v : E))` for every longitudinal parameter `u : ℝ`. -/
theorem parallelXRayProj_indicator_ball_eq_attenuatedXRayTransform {r : ℝ}
    (v : Metric.sphere (0 : E) 1) (S : E → ℝ) {y : (ℝ ∙ (v : E))ᗮ} (hy : ‖(y : E)‖ < r) (u : ℝ) :
    parallelXRayProj (v : E) ((Metric.ball (0 : E) r).indicator S) y =
      attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) 0 S
        (v, (y : E) + u • (v : E)) := by
  let q : Metric.sphere (0 : E) 1 × E := (v, (y : E) + u • (v : E))
  let L := Real.sqrt (r ^ 2 - ‖(y : E)‖ ^ 2)
  have hproj : orthogonalHyperplaneProj (v : E) q.2 = (y : E) :=
    orthogonalHyperplaneProj_add_smul_orthogonal v y u
  have hL_eq : euclideanBallHalfChord r q = L := by
    rw [euclideanBallHalfChord_eq_sqrt ((congrArg norm hproj).trans_le hy.le), hproj]
  have hexit : euclideanBallExitTime r (v, (y : E) + u • (v : E)) = 2 * L := by
    change euclideanBallExitTime r q = 2 * L; rw [euclideanBallExitTime_apply, hL_eq]
  rw [parallelXRayProj_apply, attenuatedXRayTransform_apply]
  simp only [geodesicOpticalDepth_zero, neg_zero, Real.exp_zero, one_mul,
    euclideanBallRayBundle_exitTime, euclideanBallRayBundle_geodesic]
  rw [hexit, ← setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 2 * L)),
    ← integral_indicator measurableSet_Ioo]
  let gLine : ℝ → ℝ := (Ioo (-L) L).indicator fun t ↦ S ((y : E) + t • (v : E))
  have hind_ball : (fun t : ℝ ↦ ((Metric.ball (0 : E) r).indicator S) ((y : E) + t • (v : E))) =
      gLine := by
    ext t; by_cases ht : t ∈ Ioo (-L) L
    · simp [gLine, ht, (mem_ball_add_smul_iff v y hy t).mpr ht]
    · simp [gLine, ht, mt (mem_ball_add_smul_iff v y hy t).mp ht]
  have hshift : (fun s : ℝ ↦ (Ioo 0 (2 * L)).indicator
      (fun s ↦ S (euclideanBallChordGeodesic r q s)) s) = fun s : ℝ ↦ gLine (s - L) := by
    ext s
    have hchord : euclideanBallChordGeodesic r q s = (y : E) + (s - L) • (v : E) := by
      rw [euclideanBallChordGeodesic_eq_orthogonalHyperplaneProj_add_smul, hproj, hL_eq]
    by_cases hs : s ∈ Ioo 0 (2 * L)
    · rw [indicator_of_mem hs, hchord]; dsimp only [gLine]
      rw [indicator_of_mem ((mem_Ioo_two_mul_iff_sub L s).mp hs)]
    · rw [indicator_of_notMem hs]; dsimp only [gLine]
      rw [indicator_of_notMem (mt (mem_Ioo_two_mul_iff_sub L s).mpr hs)]
  rw [hind_ball]
  change ∫ t : ℝ, gLine t =
    ∫ s : ℝ, (Ioo 0 (2 * L)).indicator (fun s ↦ S (euclideanBallChordGeodesic r q s)) s
  rw [hshift, integral_sub_right_eq_self gLine L]

/-- **Unconditional $L^\infty$ unattenuated X-ray injectivity on Euclidean balls.** In dimension
`2 ≤ Module.finrank ℝ E` and for every `0 < r`, the unattenuated geodesic X-ray transform on
`euclideanBallRayBundle r` is injective on `L^∞(Metric.ball 0 r)`. -/
theorem isAttenuatedXRayInjective_zero_euclideanBallRayBundle
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) :
    IsAttenuatedXRayInjective 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) 0 := by
  let R := euclideanBallRayBundle (E := E) r
  have hR : IsSantaloRayBundle R := isSantaloRayBundle_euclideanBallRayBundle hdim hr
  rw [isAttenuatedXRayInjective_iff]
  intro S hS hker
  obtain ⟨S₁, C, hS₁_meas, hS₁_bdd, hS_ae_S₁, -, hker_congr⟩ :=
    hR.exists_bounded_measurable_ae_eq_of_memLp_top 0 hS
  have hker_S₁ : attenuatedXRayTransform 𝓘(ℝ, E) R 0 S₁ =ᵐ[R.inwardMeasure] 0 :=
    hker_congr.trans hker
  let f : E → ℝ := (Metric.ball (0 : E) r).indicator S₁
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff measurableSet_ball).mpr
      (Integrable.mono' (integrableOn_const (C := C) measure_ball_lt_top.ne)
        hS₁_meas.aestronglyMeasurable (ae_of_all _ hS₁_bdd))
  have hker_prod : ∀ᵐ q ∂((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)),
      q ∈ euclideanBallSlabSet r → attenuatedXRayTransform 𝓘(ℝ, E) R 0 S₁ q = 0 := by
    have h1 : ∀ᵐ q ∂R.inwardMeasure, attenuatedXRayTransform 𝓘(ℝ, E) R 0 S₁ q = 0 := hker_S₁
    rwa [show R.inwardMeasure =
      ((Measure.toSphere (volume : Measure E)).prod (volume : Measure E)).restrict
        (euclideanBallSlabSet r) from rfl,
      ae_restrict_iff' (measurableSet_euclideanBallSlabSet r)] at h1
  have hproj_ae : ∀ᵐ v : Metric.sphere (0 : E) 1 ∂Measure.toSphere (volume : Measure E),
      parallelXRayProj (v : E) f =ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hker_prod] with v hv_ae
    have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
    have hmp := TauCeti.measurePreserving_orthogonalLineEquiv (v : E) hv
    have hemb : MeasurableEmbedding (TauCeti.orthogonalLineEquiv (v : E) hv) :=
      (TauCeti.orthogonalLineEquiv (v : E) hv).toHomeomorph.measurableEmbedding
    rw [← hmp.map_eq, hemb.ae_map_iff] at hv_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hv_ae] with y hy_ae
    by_cases hy : ‖(y : E)‖ < r
    · have hIoo_pos : 0 < (volume : Measure ℝ) (Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]; norm_num
      have hex : ∃ u ∈ Ioo (0 : ℝ) 1,
          ((v, (y : E) + u • (v : E)) ∈ euclideanBallSlabSet r →
            attenuatedXRayTransform 𝓘(ℝ, E) R 0 S₁ (v, (y : E) + u • (v : E)) = 0) := by
        by_contra hnone
        refine hIoo_pos.ne' (measure_mono_null (fun u hu ↦ ?_) (ae_iff.mp hy_ae))
        exact fun hp ↦ hnone ⟨u, hu, by simpa only [TauCeti.orthogonalLineEquiv_apply] using hp⟩
      obtain ⟨u₀, hu₀_mem, hu₀_imp⟩ := hex
      change parallelXRayProj (v : E) f y = 0
      rw [parallelXRayProj_indicator_ball_eq_attenuatedXRayTransform v S₁ hy u₀]
      exact hu₀_imp ((slab_coord_iff r v y u₀).mpr ⟨hu₀_mem, hy⟩)
    · change parallelXRayProj (v : E) f y = 0
      exact parallelXRayProj_indicator_ball_of_le v S₁ (not_lt.mp hy)
  have hf_base : f =ᵐ[R.baseMeasure] 0 := ae_restrict_of_ae (μ := volume) (s := Metric.ball 0 r)
    (ae_eq_zero_of_parallelXRayProj_ae_eq_zero_real hdim hf_int hproj_ae)
  refine hS_ae_S₁.trans ?_
  filter_upwards [hf_base, show ∀ᵐ x ∂R.baseMeasure, x ∈ Metric.ball (0 : E) r from
    ae_restrict_mem measurableSet_ball] with x hfx hx_ball
  dsimp only [f] at hfx; rwa [indicator_of_mem hx_ball] at hfx

/-- **$L^\infty$ difference uniqueness for the unattenuated Euclidean ball X-ray transform.** -/
theorem ae_eq_of_unattenuated_euclideanBallRayBundle_ae_eq
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r) {S₁ S₂ : E → ℝ}
    (hS₁ : MemLp S₁ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (hS₂ : MemLp S₂ ⊤ (euclideanBallRayBundle (E := E) r).baseMeasure)
    (heq : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) 0 S₁
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure]
      attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) 0 S₂) :
    S₁ =ᵐ[(euclideanBallRayBundle (E := E) r).baseMeasure] S₂ :=
  (isAttenuatedXRayInjective_zero_euclideanBallRayBundle hdim hr).ae_eq_of_ae_eq
    (isSantaloRayBundle_euclideanBallRayBundle hdim hr)
    IsSmoothSphereAttenuation.zero.continuousOn hS₁ hS₂ heq

/-- **Pointwise vanishing on `Metric.closedBall 0 r` for continuous sources in the kernel of the
unattenuated Euclidean ball X-ray transform.** -/
theorem eqOn_closedBall_of_unattenuated_euclideanBallRayBundle_ae_eq_zero
    (hdim : 2 ≤ Module.finrank ℝ E) {r : ℝ} (hr : 0 < r)
    {S : E → ℝ} (hS : ContinuousOn S (Metric.closedBall (0 : E) r))
    (hker : attenuatedXRayTransform 𝓘(ℝ, E) (euclideanBallRayBundle (E := E) r) 0 S
      =ᵐ[(euclideanBallRayBundle (E := E) r).inwardMeasure] 0) :
    EqOn S 0 (Metric.closedBall (0 : E) r) := by
  rw [← euclideanBallDomain_closureSet (0 : E) hr.ne'] at hS ⊢
  exact (isAttenuatedXRayInjective_zero_euclideanBallRayBundle hdim hr)
    |>.eqOn_closureSet_of_continuousOn (isSantaloRayBundle_euclideanBallRayBundle hdim hr) hS hker

end RayBundle

/-! ### Separating Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section SeparatingWitnesses

/-- Separating positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)`:
(a) the unit disk `euclideanBallDomain 0 1` is simple, admits the global strictly convex foliation
`x ↦ ‖x‖ ^ 2`, and `euclideanBallRayBundle 1` is a Santaló ray bundle with injective unattenuated
X-ray transform;
(b) `x ↦ -‖x‖ ^ 2` is smooth with strictly negative Hessian on nonzero vectors and fails
`IsStrictConvexFoliationOn` on `Metric.closedBall 0 1`;
(c) collapsing `exitTime` of `euclideanBallRayBundle 1` to `fun _ ↦ 0` produces a ray bundle whose
unattenuated X-ray transform vanishes identically and fails both `IsSantaloRayBundle` and
`IsAttenuatedXRayInjective` (witnessed on `fun _ ↦ (1 : ℝ)`). -/
theorem exists_euclideanBall_separating_witnesses_euclidean2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let R₀ : GeodesicRayBundle 𝓘(ℝ, V) V (Metric.sphere (0 : V) 1 × V) :=
      { euclideanBallRayBundle (E := V) 1 with exitTime := fun _ ↦ 0 }
    (IsSimpleRiemannianDomain 𝓘(ℝ, V) (euclideanBallDomain (0 : V) 1) ∧
      IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1) (fun x : V ↦ ‖x‖ ^ 2) ∧
      AdmitsStrictConvexFoliation 𝓘(ℝ, V) (euclideanBallDomain (0 : V) 1) ∧
      IsSantaloRayBundle (euclideanBallRayBundle (E := V) 1) ∧
      IsAttenuatedXRayInjective 𝓘(ℝ, V) (euclideanBallRayBundle (E := V) 1) 0) ∧
    (ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ (fun x : V ↦ -‖x‖ ^ 2) ∧
      (∀ x : V, ∀ v : TangentSpace 𝓘(ℝ, V) x, v ≠ 0 →
        hessian 𝓘(ℝ, V) (fun y : V ↦ -‖y‖ ^ 2) x v v < 0) ∧
      ¬ IsStrictConvexFoliationOn 𝓘(ℝ, V) (Metric.closedBall (0 : V) 1)
        (fun x : V ↦ -‖x‖ ^ 2)) ∧
    ((∀ (S : V → ℝ) (q : Metric.sphere (0 : V) 1 × V),
        attenuatedXRayTransform 𝓘(ℝ, V) R₀ 0 S q = 0) ∧
      MemLp (fun _ : V ↦ (1 : ℝ)) ⊤ R₀.baseMeasure ∧
      ¬ ((fun _ : V ↦ (1 : ℝ)) =ᵐ[R₀.baseMeasure] 0) ∧
      ¬ IsSantaloRayBundle R₀ ∧
      ¬ IsAttenuatedXRayInjective 𝓘(ℝ, V) R₀ 0) := by
  intro V R₀
  have hdim : 2 ≤ Module.finrank ℝ V := by simp [V]
  refine ⟨⟨isSimpleRiemannianDomain_euclideanBallDomain hdim 0 zero_lt_one,
      isStrictConvexFoliationOn_norm_sq _,
      admitsStrictConvexFoliation_euclideanBallDomain hdim 0 zero_lt_one,
      isSantaloRayBundle_euclideanBallRayBundle hdim zero_lt_one,
      isAttenuatedXRayInjective_zero_euclideanBallRayBundle hdim zero_lt_one⟩,
    ⟨(contDiff_norm_sq ℝ (E := V)).neg.contMDiff, ?_,
      exists_isStrictConvexFoliationOn_and_not_euclidean2.2.1⟩, ?_⟩
  · intro x v hv
    have hsmul : (fun y : V ↦ -‖y‖ ^ 2) = (-1 : ℝ) • (fun y : V ↦ ‖y‖ ^ 2) := by ext y; simp
    rw [hsmul, hessian_smul 𝓘(ℝ, V) (-1 : ℝ) (contDiff_norm_sq ℝ (E := V) (n := 2)).contMDiff]
    linarith [hessian_norm_sq_model_space_pos x hv]
  · have hzero_op : ∀ (S : V → ℝ) (q : Metric.sphere (0 : V) 1 × V),
        attenuatedXRayTransform 𝓘(ℝ, V) R₀ 0 S q = 0 := fun S q ↦ by
      rw [attenuatedXRayTransform_apply, show R₀.exitTime q = 0 from rfl, Ioc_self,
        Measure.restrict_empty, integral_zero_measure]
    have _ : Fact ((volume : Measure V) (Metric.ball (0 : V) 1) < ⊤) := ⟨measure_ball_lt_top⟩
    have hbase_eq : R₀.baseMeasure = (volume : Measure V).restrict (Metric.ball (0 : V) 1) := rfl
    have _ : IsFiniteMeasure R₀.baseMeasure := by rw [hbase_eq]; infer_instance
    have hmemLp : MemLp (fun _ : V ↦ (1 : ℝ)) ⊤ R₀.baseMeasure := memLp_top_const 1
    have hball_pos : 0 < R₀.baseMeasure univ := by
      rw [hbase_eq, Measure.restrict_apply_univ]
      exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
    have hnot_ae : ¬ ((fun _ : V ↦ (1 : ℝ)) =ᵐ[R₀.baseMeasure] 0) := fun hae ↦ by
      have hnull := ae_iff.mp hae
      have huniv : {x : V | ¬ (1 : ℝ) = 0} = univ := by ext x; simp
      rw [show {x : V | ¬ (fun _ : V ↦ (1 : ℝ)) x = (0 : V → ℝ) x} =
        {x : V | ¬ (1 : ℝ) = 0} from rfl, huniv] at hnull
      exact hball_pos.ne' hnull
    have hnot_inj : ¬ IsAttenuatedXRayInjective 𝓘(ℝ, V) R₀ 0 := fun hinj ↦
      hnot_ae (hinj (fun _ : V ↦ (1 : ℝ)) hmemLp (ae_of_all _ (hzero_op _)))
    have hnot_santalo : ¬ IsSantaloRayBundle R₀ := fun hS ↦ by
      let e₀ : V := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      have he₀ : ‖e₀‖ = 1 := by dsimp only [V, e₀]; simp
      let z₀ : TangentBundle 𝓘(ℝ, V) V :=
        ⟨e₀, (NormedSpace.fromTangentSpace e₀).symm (-e₀)⟩
      have hz₀ : z₀ ∈ R₀.domain.inwardBoundarySet 𝓘(ℝ, V) := by
        change z₀ ∈ (euclideanBallDomain (0 : V) 1).inwardBoundarySet 𝓘(ℝ, V)
        rw [RiemannianBoundaryDomain.mem_inwardBoundarySet_iff,
          euclideanBallDomain_boundarySet 0 one_ne_zero, euclideanBallDomain_definingFun]
        refine ⟨by simpa [z₀, Metric.mem_sphere, dist_zero_right] using he₀, ?_, ?_⟩
        · dsimp only [z₀]; rwa [norm_tangentSpace_vectorSpace,
            ContinuousLinearEquiv.apply_symm_apply, norm_neg]
        · dsimp only [z₀]; rw [mvfderiv_shiftedNormSq_apply,
            ContinuousLinearEquiv.apply_symm_apply, sub_zero, inner_neg_right,
            real_inner_self_eq_norm_sq, he₀]; norm_num
      obtain ⟨q, hq_act, _⟩ := hS.isBoundaryGeodesicRayBundle.inwardBoundarySet_subset hz₀
      rw [GeodesicRayBundle.mem_activeInwardSet_iff] at hq_act
      exact lt_irrefl (0 : ℝ) hq_act
    exact ⟨hzero_op, hmemLp, hnot_ae, hnot_santalo, hnot_inj⟩

end SeparatingWitnesses

end PaperLib.Geometry.Integral.GeodesicXRayTransform
