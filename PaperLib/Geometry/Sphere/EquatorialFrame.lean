module

public import PaperLib.Geometry.Sphere.Cap
public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Triangle
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric

/-!
# Ambient 3D Cross/Triple Products and Measurable Equatorial Frames on `S²`

Working on the Euclidean space `E3 = EuclideanSpace ℝ (Fin 3)` and unit 2-sphere
`S2 = Metric.sphere (0 : E3) 1`, this module establishes:

1. **Ambient cross and triple products (`Geometry.Sphere.cross3`, `Geometry.Sphere.tripleProd3`)**:
   bridged to `EuclideanSpace.cross` and `EuclideanSpace.tripleProd`, equipped with algebraic
   identities, the continuous bilinear map `Geometry.Sphere.cross3BL`, continuity, `HasDerivAt`,
   and `ContDiff` stability.
2. **Measurable equatorial frame (`Geometry.Sphere.orthBasisFrame`) and equatorial circle
   (`Geometry.Sphere.equatorVec`)**: a Borel measurable positively oriented orthonormal basis of
   `(ℝ ∙ (u : E3))ᗮ` at every `u : S2` satisfying `cross3 b₀ b₁ = u`, together with the
   `2π`-periodic parametrization `equatorVec u θ = cos θ • b₀ + sin θ • b₁` and inner/cross
   product formulas.
3. **Orthogonal frame transport (`Geometry.Sphere.orthAct`)**: transitive `O(3)`-action on `S2`
   preserving `(volume : Measure E3).toSphere` and carrying orthonormal triples between points.

## Main declarations

- `Geometry.Sphere.E3`, `Geometry.Sphere.S2`: ambient 3D Euclidean space and unit 2-sphere.
- `Geometry.Sphere.cross3`, `Geometry.Sphere.tripleProd3`, `Geometry.Sphere.cross3L`,
  `Geometry.Sphere.cross3BL`: 3D cross and triple products and derivative/regularity API.
- `Geometry.Sphere.stdBasisS2`, `Geometry.Sphere.orthBasisFrame`, `Geometry.Sphere.equatorVec`:
  standard unit basis vectors, measurable tangent frame on `S2`, and equatorial circle map.
- `Geometry.Sphere.orthAct`, `Geometry.Sphere.exists_orth_map_triple`,
  `Geometry.Sphere.measurePreserving_orthAct`: `O(3)` frame transport and surface-measure
  invariance on `S2`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Matrix

namespace Geometry.Sphere

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit 2-sphere `S² ⊆ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

/-! ### 1. Cross Product and Triple Product in `E3` -/

section CrossAndTriple

/-- The 3D Euclidean cross product on `E3`, bridged to `EuclideanSpace.cross`. -/
@[expose] def cross3 (a b : E3) : E3 := EuclideanSpace.cross a b

/-- Definitional unfolding of `Geometry.Sphere.cross3`. -/
theorem cross3_def (a b : E3) : cross3 a b = EuclideanSpace.cross a b := rfl

/-- Identification of `Geometry.Sphere.cross3` with `EuclideanSpace.cross`. -/
@[grind =]
theorem cross3_eq_cross (a b : E3) : cross3 a b = a.cross b := rfl

/-- Underlying coordinate tuple of `Geometry.Sphere.cross3`. -/
theorem ofLp_cross3 (a b : E3) : (cross3 a b).ofLp = a.ofLp ⨯₃ b.ofLp := rfl

/-- The scalar triple product `⟪a, cross3 b c⟫_ℝ` on `E3`. -/
@[expose] def tripleProd3 (a b c : E3) : ℝ := ⟪a, cross3 b c⟫_ℝ

/-- Definitional unfolding of `Geometry.Sphere.tripleProd3`. -/
theorem tripleProd3_def (a b c : E3) : tripleProd3 a b c = ⟪a, cross3 b c⟫_ℝ := rfl

/-- Identification of `Geometry.Sphere.tripleProd3` with `EuclideanSpace.tripleProd`. -/
@[simp, grind =]
theorem tripleProd3_eq_tripleProd (a b c : E3) :
    tripleProd3 a b c = EuclideanSpace.tripleProd a b c := rfl

/-- Antisymmetry of `cross3`. -/
theorem cross3_anticomm (a b : E3) : cross3 b a = -cross3 a b :=
  EuclideanSpace.cross_anticomm a b

/-- Self cross product vanishes. -/
@[simp, grind =]
theorem cross3_self (a : E3) : cross3 a a = 0 :=
  EuclideanSpace.cross_self a

/-- Left additivity of `cross3`. -/
theorem cross3_add_left (a₁ a₂ b : E3) : cross3 (a₁ + a₂) b = cross3 a₁ b + cross3 a₂ b :=
  EuclideanSpace.cross_add_left a₁ a₂ b

/-- Right additivity of `cross3`. -/
theorem cross3_add_right (a b₁ b₂ : E3) : cross3 a (b₁ + b₂) = cross3 a b₁ + cross3 a b₂ :=
  EuclideanSpace.cross_add_right a b₁ b₂

/-- Left scalar multiplication for `cross3`. -/
theorem cross3_smul_left (c : ℝ) (a b : E3) : cross3 (c • a) b = c • cross3 a b :=
  EuclideanSpace.cross_smul_left c a b

/-- Right scalar multiplication for `cross3`. -/
theorem cross3_smul_right (c : ℝ) (a b : E3) : cross3 a (c • b) = c • cross3 a b :=
  EuclideanSpace.cross_smul_right c a b

/-- Left negation for `cross3`. -/
@[simp]
theorem cross3_neg_left (a b : E3) : cross3 (-a) b = -cross3 a b := by
  simpa only [neg_one_smul] using cross3_smul_left (-1) a b

/-- Right negation for `cross3`. -/
@[simp]
theorem cross3_neg_right (a b : E3) : cross3 a (-b) = -cross3 a b := by
  simpa only [neg_one_smul] using cross3_smul_right (-1) a b

/-- Left subtraction for `cross3`. -/
theorem cross3_sub_left (a₁ a₂ b : E3) : cross3 (a₁ - a₂) b = cross3 a₁ b - cross3 a₂ b := by
  rw [sub_eq_add_neg, cross3_add_left, cross3_neg_left, ← sub_eq_add_neg]

/-- Right subtraction for `cross3`. -/
theorem cross3_sub_right (a b₁ b₂ : E3) : cross3 a (b₁ - b₂) = cross3 a b₁ - cross3 a b₂ := by
  rw [sub_eq_add_neg, cross3_add_right, cross3_neg_right, ← sub_eq_add_neg]

/-- Orthogonality of `a` to `cross3 a b`. -/
@[simp, grind =]
theorem inner_self_cross3 (a b : E3) : ⟪a, cross3 a b⟫_ℝ = 0 :=
  EuclideanSpace.inner_self_cross a b

/-- Orthogonality of `b` to `cross3 a b`. -/
@[simp, grind =]
theorem inner_cross3_self (a b : E3) : ⟪b, cross3 a b⟫_ℝ = 0 :=
  EuclideanSpace.inner_cross_self a b

/-- Lagrange identity `⟪cross3 a b, cross3 c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ`.
-/
theorem inner_cross3_cross3 (a b c d : E3) :
    ⟪cross3 a b, cross3 c d⟫_ℝ = ⟪a, c⟫_ℝ * ⟪b, d⟫_ℝ - ⟪a, d⟫_ℝ * ⟪b, c⟫_ℝ :=
  EuclideanSpace.inner_cross_cross a b c d

/-- Squared norm of `cross3 a b`. -/
theorem norm_sq_cross3 (a b : E3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2 :=
  EuclideanSpace.norm_sq_cross a b

/-- BAC–CAB vector triple product identity `cross3 a (cross3 b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c`.
-/
theorem cross3_cross3 (a b c : E3) :
    cross3 a (cross3 b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c :=
  EuclideanSpace.cross_cross_right a b c

/-- Left-associated BAC–CAB identity `cross3 (cross3 a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a`. -/
theorem cross3_cross3_left (a b c : E3) :
    cross3 (cross3 a b) c = ⟪a, c⟫_ℝ • b - ⟪b, c⟫_ℝ • a :=
  EuclideanSpace.cross_cross_left a b c

/-- Cyclic invariance of the scalar triple product. -/
theorem tripleProd3_cyclic (a b c : E3) : tripleProd3 a b c = tripleProd3 b c a :=
  EuclideanSpace.tripleProd_cyclic a b c

/-- Swapping the last two arguments negates the scalar triple product. -/
theorem tripleProd3_swap_last (a b c : E3) : tripleProd3 a c b = -tripleProd3 a b c :=
  EuclideanSpace.tripleProd_swap_last a b c

/-- `tripleProd3 a b c` equals the `3 × 3` determinant with rows `a`, `b`, `c`. -/
theorem tripleProd3_eq_det (a b c : E3) :
    tripleProd3 a b c = Matrix.det (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]) :=
  EuclideanSpace.tripleProd_eq_det a b c

/-- Curried continuous linear map for `cross3 a`. -/
@[expose] def cross3L (a : E3) : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3 a
      map_add' := cross3_add_right a
      map_smul' := fun c b ↦ cross3_smul_right c a b }

/-- Bilinear continuous linear map realizing `cross3`. -/
@[expose] def cross3BL : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := cross3L
      map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun b ↦ cross3_add_left a₁ a₂ b
      map_smul' := fun c a ↦ ContinuousLinearMap.ext fun b ↦ cross3_smul_left c a b }

@[simp]
theorem cross3BL_apply (a b : E3) : cross3BL a b = cross3 a b := rfl

/-- Joint continuity of `cross3`. -/
@[continuity, fun_prop]
theorem continuous_cross3 : Continuous fun p : E3 × E3 ↦ cross3 p.1 p.2 :=
  isBoundedBilinearMap_apply.continuous.comp
    ((cross3BL.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Product rule for `HasDerivAt` of `cross3 (f t) (g t)`. -/
theorem hasDerivAt_cross3 {f g : ℝ → E3} {f' g' : E3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') t := by
  have hL : HasDerivAt (fun s ↦ cross3BL (f s)) (cross3BL f') t :=
    cross3BL.hasFDerivAt.comp_hasDerivAt t hf
  simpa only [cross3BL_apply] using hL.clm_apply hg

/-- `ContDiffAt` stability for `cross3`. -/
theorem contDiffAt_cross3 {n : WithTop ℕ∞} {f g : ℝ → E3} {t : ℝ}
    (hf : ContDiffAt ℝ n f t) (hg : ContDiffAt ℝ n g t) :
    ContDiffAt ℝ n (fun s ↦ cross3 (f s) (g s)) t :=
  (cross3BL.contDiff.contDiffAt.comp t hf).clm_apply hg

/-- `ContDiff` stability for `cross3`. -/
theorem contDiff_cross3 {n : WithTop ℕ∞} {f g : ℝ → E3}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun s ↦ cross3 (f s) (g s) :=
  (cross3BL.contDiff.comp hf).clm_apply hg

end CrossAndTriple

/-! ### 2. Measurable Equatorial Frames on `S²` -/

section EquatorialFrame

/-- Standard coordinate unit vectors in `S² ⊆ ℝ³`. -/
@[expose] def stdBasisS2 (i : Fin 3) : S2 :=
  ⟨EuclideanSpace.single i 1, by simp⟩

/-- Definitional unfolding of `stdBasisS2`. -/
theorem stdBasisS2_def (i : Fin 3) :
    (stdBasisS2 i : E3) = EuclideanSpace.single i 1 := rfl

@[simp, grind =]
theorem coe_stdBasisS2 (i : Fin 3) :
    (stdBasisS2 i : E3) = EuclideanSpace.single i 1 := rfl

private lemma cross3_stdBasisS2_two_zero :
    cross3 (stdBasisS2 2 : E3) (stdBasisS2 0 : E3) = (stdBasisS2 1 : E3) := by
  ext i; fin_cases i <;> simp [cross3_def, EuclideanSpace.ofLp_cross, cross_apply,
    EuclideanSpace.single]

private lemma cross3_stdBasisS2_zero_one :
    cross3 (stdBasisS2 0 : E3) (stdBasisS2 1 : E3) = (stdBasisS2 2 : E3) := by
  ext i; fin_cases i <;> simp [cross3_def, EuclideanSpace.ofLp_cross, cross_apply,
    EuclideanSpace.single]

private lemma cross3_stdBasisS2_two_eq_zero_iff (u : E3) :
    cross3 (stdBasisS2 2 : E3) u = 0 ↔ u 0 = 0 ∧ u 1 = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E3 ↦ v.ofLp 0) h
    have h1 := congrArg (fun v : E3 ↦ v.ofLp 1) h
    simp only [cross3_def, EuclideanSpace.ofLp_cross, cross_apply, coe_stdBasisS2,
      EuclideanSpace.single, WithLp.ofLp_zero, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] at h0 h1
    norm_num at h0 h1
    exact ⟨h1, h0⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i <;> simp [cross3_def, EuclideanSpace.ofLp_cross, cross_apply,
      EuclideanSpace.single, h0, h1]

private def orthVec0 (u : S2) : E3 :=
  if cross3 (stdBasisS2 2 : E3) (u : E3) = 0 then (stdBasisS2 0 : E3)
  else ‖cross3 (stdBasisS2 2 : E3) (u : E3)‖⁻¹ • cross3 (stdBasisS2 2 : E3) (u : E3)

private def orthVec1 (u : S2) : E3 :=
  cross3 (u : E3) (orthVec0 u)

private lemma inner_orthVec0 (u : S2) : ⟪(u : E3), orthVec0 u⟫_ℝ = 0 := by
  dsimp only [orthVec0]
  split_ifs with hz
  · obtain ⟨h0, _⟩ := (cross3_stdBasisS2_two_eq_zero_iff (u : E3)).mp hz
    simpa [EuclideanSpace.inner_single_right] using h0
  · rw [real_inner_smul_right, inner_cross3_self, mul_zero]

private lemma norm_orthVec0 (u : S2) : ‖orthVec0 u‖ = 1 := by
  dsimp only [orthVec0]
  split_ifs with hz
  · exact norm_eq_of_mem_sphere (stdBasisS2 0)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma inner_orthVec1 (u : S2) : ⟪(u : E3), orthVec1 u⟫_ℝ = 0 :=
  inner_self_cross3 (u : E3) (orthVec0 u)

private lemma inner_orthVec0_orthVec1 (u : S2) : ⟪orthVec0 u, orthVec1 u⟫_ℝ = 0 :=
  inner_cross3_self (u : E3) (orthVec0 u)

private lemma norm_orthVec1 (u : S2) : ‖orthVec1 u‖ = 1 := by
  have hsq : ‖orthVec1 u‖ ^ 2 = 1 := by
    rw [orthVec1, norm_sq_cross3, norm_eq_of_mem_sphere u, norm_orthVec0 u, inner_orthVec0 u]
    ring
  nlinarith [norm_nonneg (orthVec1 u)]

private lemma cross3_orthVec0_orthVec1 (u : S2) :
    cross3 (orthVec0 u) (orthVec1 u) = (u : E3) := by
  have h0u : ⟪orthVec0 u, (u : E3)⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_orthVec0 u
  rw [orthVec1, cross3_cross3, real_inner_self_eq_norm_sq, norm_orthVec0 u, h0u]
  simp

private lemma finrank_orth_unit (u : S2) :
    Module.finrank ℝ (ℝ ∙ (u : E3))ᗮ = 2 := by
  have hu0 : (u : E3) ≠ 0 := by
    intro h; have := norm_eq_of_mem_sphere u; rw [h, norm_zero] at this; norm_num at this
  have h := (ℝ ∙ (u : E3)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at h
  omega

private lemma orthonormal_orthVec (u : S2) :
    Orthonormal ℝ
      ![(⟨orthVec0 u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (inner_orthVec0 u)⟩ : (ℝ ∙ (u : E3))ᗮ),
        ⟨orthVec1 u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (inner_orthVec1 u)⟩] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [real_inner_self_eq_norm_sq, norm_orthVec0, one_pow]
  · exact inner_orthVec0_orthVec1 u
  · rw [real_inner_comm]; exact inner_orthVec0_orthVec1 u
  · rw [real_inner_self_eq_norm_sq, norm_orthVec1, one_pow]

/-- Measurable orthonormal basis of the tangent hyperplane `(ℝ ∙ (u : E3))ᗮ` at `u : S2`,
oriented so that `cross3 (orthBasisFrame u 0) (orthBasisFrame u 1) = (u : E3)`. -/
def orthBasisFrame (u : S2) : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ (u : E3))ᗮ :=
  OrthonormalBasis.mk (𝕜 := ℝ)
    (v := ![⟨orthVec0 u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_orthVec0 u)⟩,
      ⟨orthVec1 u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (inner_orthVec1 u)⟩])
    (orthonormal_orthVec u)
    (by
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [finrank_span_eq_card (orthonormal_orthVec u).linearIndependent,
        Fintype.card_fin, finrank_orth_unit u])

private lemma coe_orthBasisFrame_zero (u : S2) : (orthBasisFrame u 0 : E3) = orthVec0 u := by
  simp [orthBasisFrame]

private lemma coe_orthBasisFrame_one (u : S2) : (orthBasisFrame u 1 : E3) = orthVec1 u := by
  simp [orthBasisFrame]

/-- At the north pole `stdBasisS2 2`, `orthBasisFrame` reduces to `stdBasisS2 0`. -/
theorem coe_orthBasisFrame_stdBasisS2_two_zero :
    (orthBasisFrame (stdBasisS2 2) 0 : E3) = (stdBasisS2 0 : E3) := by
  rw [coe_orthBasisFrame_zero]; simp [orthVec0]

/-- At the north pole `stdBasisS2 2`, the second frame vector reduces to `stdBasisS2 1`. -/
theorem coe_orthBasisFrame_stdBasisS2_two_one :
    (orthBasisFrame (stdBasisS2 2) 1 : E3) = (stdBasisS2 1 : E3) := by
  rw [coe_orthBasisFrame_one, orthVec1, ← coe_orthBasisFrame_zero,
    coe_orthBasisFrame_stdBasisS2_two_zero]
  exact cross3_stdBasisS2_two_zero

/-- Orthogonality of `orthBasisFrame u i` to `u`. -/
@[simp, grind =]
theorem inner_coe_orthBasisFrame (u : S2) (i : Fin 2) :
    ⟪(u : E3), (orthBasisFrame u i : E3)⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (orthBasisFrame u i).2

/-- Inner product of the two frame vectors `(orthBasisFrame u 0, orthBasisFrame u 1)` vanishes. -/
@[simp, grind =]
theorem inner_orthBasisFrame_zero_one (u : S2) :
    ⟪(orthBasisFrame u 0 : E3), (orthBasisFrame u 1 : E3)⟫_ℝ = 0 :=
  (orthBasisFrame u).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Unit norm of `orthBasisFrame u i` in `E3`. -/
@[simp, grind =]
theorem norm_coe_orthBasisFrame (u : S2) (i : Fin 2) :
    ‖(orthBasisFrame u i : E3)‖ = 1 := by
  fin_cases i
  · dsimp; rw [coe_orthBasisFrame_zero]; exact norm_orthVec0 u
  · dsimp; rw [coe_orthBasisFrame_one]; exact norm_orthVec1 u

/-- Positive orientation `cross3 (orthBasisFrame u 0) (orthBasisFrame u 1) = (u : E3)`. -/
@[simp, grind =]
theorem cross3_orthBasisFrame (u : S2) :
    cross3 (orthBasisFrame u 0 : E3) (orthBasisFrame u 1 : E3) = (u : E3) := by
  rw [coe_orthBasisFrame_zero, coe_orthBasisFrame_one]
  exact cross3_orthVec0_orthVec1 u

/-- Positive orientation `cross3 (orthBasisFrame u 1) u = orthBasisFrame u 0`. -/
@[simp, grind =]
theorem cross3_orthBasisFrame_one_pole (u : S2) :
    cross3 (orthBasisFrame u 1 : E3) (u : E3) = (orthBasisFrame u 0 : E3) := by
  calc cross3 (orthBasisFrame u 1 : E3) (u : E3)
      = cross3 (orthBasisFrame u 1 : E3)
          (cross3 (orthBasisFrame u 0 : E3) (orthBasisFrame u 1 : E3)) := by
        rw [cross3_orthBasisFrame u]
    _ = (orthBasisFrame u 0 : E3) := by
        rw [cross3_cross3, real_inner_self_eq_norm_sq, norm_coe_orthBasisFrame u 1, one_pow,
          one_smul, real_inner_comm, inner_orthBasisFrame_zero_one u, zero_smul, sub_zero]

/-- Positive orientation `cross3 u (orthBasisFrame u 0) = orthBasisFrame u 1`. -/
@[simp, grind =]
theorem cross3_pole_orthBasisFrame_zero (u : S2) :
    cross3 (u : E3) (orthBasisFrame u 0 : E3) = (orthBasisFrame u 1 : E3) := by
  rw [coe_orthBasisFrame_zero, coe_orthBasisFrame_one]; rfl

/-- Borelian measurability of `u ↦ (orthBasisFrame u i : E3)`. -/
theorem measurable_orthBasisFrame_coe (i : Fin 2) :
    Measurable fun u : S2 ↦ (orthBasisFrame u i : E3) := by
  have hS : MeasurableSet {u : S2 | cross3 (stdBasisS2 2 : E3) (u : E3) = 0} :=
    (isClosed_eq (continuous_cross3.comp (continuous_const.prodMk continuous_subtype_val))
      continuous_const).measurableSet
  have h0 : Measurable orthVec0 := by
    have heq : orthVec0 = {u : S2 | cross3 (stdBasisS2 2 : E3) (u : E3) = 0}.piecewise
        (fun _ ↦ (stdBasisS2 0 : E3))
        (fun u ↦ ‖cross3 (stdBasisS2 2 : E3) (u : E3)‖⁻¹ •
          cross3 (stdBasisS2 2 : E3) (u : E3)) :=
      funext fun u ↦ by simp [orthVec0, Set.piecewise]
    rw [heq]
    refine Measurable.piecewise hS measurable_const ?_
    exact (continuous_cross3.comp
      (continuous_const.prodMk continuous_subtype_val)).measurable.norm.inv.smul
      (continuous_cross3.comp (continuous_const.prodMk continuous_subtype_val)).measurable
  fin_cases i <;> dsimp
  · rw [show (fun u : S2 ↦ (orthBasisFrame u 0 : E3)) = orthVec0 from
      funext coe_orthBasisFrame_zero]
    exact h0
  · rw [show (fun u : S2 ↦ (orthBasisFrame u 1 : E3)) = orthVec1 from
      funext coe_orthBasisFrame_one]
    exact continuous_cross3.measurable.comp
      ((continuous_subtype_val : Continuous fun u : S2 ↦ (u : E3)).measurable.prodMk h0)

/-- The unit vector at angle `θ` on the great circle orthogonal to `u : S2`. -/
def equatorVec (u : S2) (θ : ℝ) : S2 :=
  ⟨Real.cos θ • (orthBasisFrame u 0 : E3) + Real.sin θ • (orthBasisFrame u 1 : E3),
    mem_sphere_zero_iff_norm.mpr <| TauCeti.norm_cos_smul_add_sin_smul
      ⟨(orthBasisFrame u 0 : E3), mem_sphere_zero_iff_norm.mpr (norm_coe_orthBasisFrame u 0)⟩
      ⟨(orthBasisFrame u 1 : E3), mem_sphere_zero_iff_norm.mpr (norm_coe_orthBasisFrame u 1)⟩
      (inner_orthBasisFrame_zero_one u) θ⟩

/-- Definitional unfolding of `Geometry.Sphere.equatorVec`. -/
theorem equatorVec_def (u : S2) (θ : ℝ) :
    (equatorVec u θ : E3) =
      Real.cos θ • (orthBasisFrame u 0 : E3) + Real.sin θ • (orthBasisFrame u 1 : E3) := by
  unfold equatorVec; rfl

/-- Coercion formula for `Geometry.Sphere.equatorVec`. -/
@[simp, grind =]
theorem coe_equatorVec (u : S2) (θ : ℝ) :
    (equatorVec u θ : E3) =
      Real.cos θ • (orthBasisFrame u 0 : E3) + Real.sin θ • (orthBasisFrame u 1 : E3) := by
  unfold equatorVec; rfl

/-- `equatorVec u θ` is orthogonal to `u`. -/
@[grind =]
theorem equatorVec_orth (u : S2) (θ : ℝ) :
    ⟪(u : E3), (equatorVec u θ : E3)⟫_ℝ = 0 := by
  rw [coe_equatorVec, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_coe_orthBasisFrame, inner_coe_orthBasisFrame, mul_zero, mul_zero, add_zero]

/-- Joint Borel measurability of `(u, θ) ↦ equatorVec u θ`. -/
theorem equatorVec_measurable : Measurable fun p : S2 × ℝ ↦ equatorVec p.1 p.2 := by
  refine Measurable.subtype_mk ?_
  exact ((Real.continuous_cos.measurable.comp measurable_snd).smul
    ((measurable_orthBasisFrame_coe 0).comp measurable_fst)).add
    ((Real.continuous_sin.measurable.comp measurable_snd).smul
      ((measurable_orthBasisFrame_coe 1).comp measurable_fst))

/-- Continuity of `equatorVec u` in the angle `θ`. -/
@[continuity, fun_prop]
theorem continuous_equatorVec_right (u : S2) : Continuous (equatorVec u) :=
  Continuous.subtype_mk ((Real.continuous_cos.smul continuous_const).add
    (Real.continuous_sin.smul continuous_const)) _

/-- `2π`-periodicity of `equatorVec u`. -/
@[simp]
theorem equatorVec_add_two_pi (u : S2) (θ : ℝ) :
    equatorVec u (θ + 2 * Real.pi) = equatorVec u θ :=
  Subtype.ext (by rw [coe_equatorVec, coe_equatorVec, Real.cos_add_two_pi, Real.sin_add_two_pi])

/-- Half-period negation `equatorVec u (θ + π) = -equatorVec u θ`. -/
@[simp]
theorem equatorVec_add_pi (u : S2) (θ : ℝ) :
    equatorVec u (θ + Real.pi) = -equatorVec u θ := by
  apply Subtype.ext
  change (equatorVec u (θ + Real.pi) : E3) = -(equatorVec u θ : E3)
  rw [coe_equatorVec, coe_equatorVec, Real.cos_add_pi, Real.sin_add_pi, neg_smul, neg_smul,
    neg_add]

/-- Inner product of two equatorial vectors along the same great circle. -/
theorem inner_equatorVec_equatorVec (u : S2) (θ₁ θ₂ : ℝ) :
    ⟪(equatorVec u θ₁ : E3), (equatorVec u θ₂ : E3)⟫_ℝ = Real.cos (θ₂ - θ₁) := by
  have h01 := inner_orthBasisFrame_zero_one u
  have h10 : ⟪(orthBasisFrame u 1 : E3), (orthBasisFrame u 0 : E3)⟫_ℝ = 0 := by
    rw [real_inner_comm, h01]
  have h00 : ⟪(orthBasisFrame u 0 : E3), (orthBasisFrame u 0 : E3)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_orthBasisFrame, one_pow]
  have h11 : ⟪(orthBasisFrame u 1 : E3), (orthBasisFrame u 1 : E3)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_coe_orthBasisFrame, one_pow]
  rw [coe_equatorVec, coe_equatorVec, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h00, h01, h10, h11, Real.cos_sub]
  ring

/-- Cross-product norm `‖cross3 (equatorVec u θ₁) (equatorVec u θ₂)‖ = |sin (θ₂ - θ₁)|`. -/
theorem norm_cross3_equatorVec (u : S2) (θ₁ θ₂ : ℝ) :
    ‖cross3 (equatorVec u θ₁ : E3) (equatorVec u θ₂ : E3)‖ = |Real.sin (θ₂ - θ₁)| := by
  have hsq : ‖cross3 (equatorVec u θ₁ : E3) (equatorVec u θ₂ : E3)‖ ^ 2 =
      |Real.sin (θ₂ - θ₁)| ^ 2 := by
    rw [norm_sq_cross3, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere,
      inner_equatorVec_equatorVec, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (θ₂ - θ₁)]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

end EquatorialFrame

/-! ### 3. Orthogonal Frame Transport on `S²` -/

section FrameTransport

/-- Build an `Orthonormal ℝ ![v₀, v₁, v₂]` witness from pairwise norms and inner products. -/
theorem orthonormal_triple {v₀ v₁ v₂ : E3}
    (h0 : ‖v₀‖ = 1) (h1 : ‖v₁‖ = 1) (h2 : ‖v₂‖ = 1)
    (h01 : ⟪v₀, v₁⟫_ℝ = 0) (h02 : ⟪v₀, v₂⟫_ℝ = 0) (h12 : ⟪v₁, v₂⟫_ℝ = 0) :
    Orthonormal ℝ ![v₀, v₁, v₂] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> dsimp
  · rw [real_inner_self_eq_norm_sq, h0, one_pow]
  · exact h01
  · exact h02
  · rw [real_inner_comm]; exact h01
  · rw [real_inner_self_eq_norm_sq, h1, one_pow]
  · exact h12
  · rw [real_inner_comm]; exact h02
  · rw [real_inner_comm]; exact h12
  · rw [real_inner_self_eq_norm_sq, h2, one_pow]

/-- Orthonormality of `(u, orthBasisFrame u 0, orthBasisFrame u 1)` for any `u : S2`. -/
theorem orthonormal_triple_of_frame (u : S2) :
    Orthonormal ℝ ![(u : E3), (orthBasisFrame u 0 : E3), (orthBasisFrame u 1 : E3)] :=
  orthonormal_triple (norm_eq_of_mem_sphere u) (norm_coe_orthBasisFrame u 0)
    (norm_coe_orthBasisFrame u 1) (inner_coe_orthBasisFrame u 0) (inner_coe_orthBasisFrame u 1)
    (inner_orthBasisFrame_zero_one u)

/-- Existence of an orthogonal matrix `Q ∈ O(3)` mapping one orthonormal triple in `E3` to
another. -/
theorem exists_orth_map_triple {u₀ u₁ u₂ v₀ v₁ v₂ : E3}
    (hu : Orthonormal ℝ ![u₀, u₁, u₂]) (hv : Orthonormal ℝ ![v₀, v₁, v₂]) :
    ∃ Q : Matrix.orthogonalGroup (Fin 3) ℝ,
      orthToLinearIsometryEquiv Q u₀ = v₀ ∧
      orthToLinearIsometryEquiv Q u₁ = v₁ ∧
      orthToLinearIsometryEquiv Q u₂ = v₂ := by
  have htop_u : ⊤ ≤ Submodule.span ℝ (Set.range ![u₀, u₁, u₂]) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  have htop_v : ⊤ ≤ Submodule.span ℝ (Set.range ![v₀, v₁, v₂]) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  let Bu := OrthonormalBasis.mk hu htop_u
  let Bv := OrthonormalBasis.mk hv htop_v
  let U : E3 ≃ₗᵢ[ℝ] E3 := Bu.equiv Bv (Equiv.refl _)
  obtain ⟨Q, hQ⟩ := orthToLinearIsometryEquiv_surjective 3 U
  have hmap (i : Fin 3) : orthToLinearIsometryEquiv Q (![u₀, u₁, u₂] i) = ![v₀, v₁, v₂] i := by
    have hUi : U (Bu i) = Bv i := by simp [U, OrthonormalBasis.equiv_apply]
    have h1 : Bu i = ![u₀, u₁, u₂] i := by simp [Bu]
    have h2 : Bv i = ![v₀, v₁, v₂] i := by simp [Bv]
    rw [← h1, ← h2, ← hUi]
    exact LinearIsometryEquiv.congr_fun hQ (Bu i)
  exact ⟨Q, hmap 0, hmap 1, hmap 2⟩

/-- Action of `Q ∈ O(3)` on `S2`. -/
def orthAct (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (x : S2) : S2 :=
  (orthToLinearIsometryEquiv Q).sphereEquiv 1 x

/-- Definitional unfolding of `Geometry.Sphere.orthAct`. -/
theorem orthAct_def (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (x : S2) :
    orthAct Q x = (orthToLinearIsometryEquiv Q).sphereEquiv 1 x := by
  unfold orthAct; rfl

/-- Ambient coercion of `orthAct Q x`. -/
@[simp, grind =]
theorem coe_orthAct (Q : Matrix.orthogonalGroup (Fin 3) ℝ) (x : S2) :
    (orthAct Q x : E3) = orthToLinearIsometryEquiv Q (x : E3) := by
  rw [orthAct_def]
  exact LinearIsometryEquiv.coe_sphereEquiv_apply (orthToLinearIsometryEquiv Q) 1 x

/-- Multiplicativity of `orthAct` under matrix multiplication in `O(3)`. -/
@[simp]
theorem orthAct_mul (Q R : Matrix.orthogonalGroup (Fin 3) ℝ) (x : S2) :
    orthAct (Q * R) x = orthAct Q (orthAct R x) := by
  apply Subtype.ext; simp [coe_orthAct, map_mul]

/-- Joint continuity of `(Q, x) ↦ orthAct Q x`. -/
@[continuity, fun_prop]
theorem continuous_orthAct : Continuous (Function.uncurry orthAct) := by
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous fun p : Matrix.orthogonalGroup (Fin 3) ℝ × S2 ↦
      (orthToLinearIsometryEquiv p.1).toContinuousLinearMap (p.2 : E3) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((continuous_orthToLinearIsometryEquiv 3).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  exact hc.congr fun p ↦ (coe_orthAct p.1 p.2).symm

/-- Every `Q ∈ O(3)` preserves the spherical surface measure `(volume : Measure E3).toSphere`. -/
theorem measurePreserving_orthAct (Q : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (orthAct Q)
      (volume : Measure E3).toSphere (volume : Measure E3).toSphere := by
  have heq : orthAct Q = (orthToLinearIsometryEquiv Q).sphereEquiv 1 :=
    funext fun x ↦ orthAct_def Q x
  rw [heq]
  exact InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume
    (orthToLinearIsometryEquiv Q)

/-- Concrete positive and orthogonal witnesses for `orthBasisFrame` and `equatorVec`. -/
theorem orthBasisFrame_stdBasisS2_two_witness :
    cross3 (orthBasisFrame (stdBasisS2 2) 0 : E3) (orthBasisFrame (stdBasisS2 2) 1 : E3) =
      (stdBasisS2 2 : E3) ∧
    equatorVec (stdBasisS2 2) 0 = stdBasisS2 0 ∧
    equatorVec (stdBasisS2 2) (Real.pi / 2) = stdBasisS2 1 := by
  refine ⟨cross3_orthBasisFrame (stdBasisS2 2), Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_equatorVec, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      coe_orthBasisFrame_stdBasisS2_two_zero]
  · rw [coe_equatorVec, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul, zero_add,
      coe_orthBasisFrame_stdBasisS2_two_one]

end FrameTransport

end Geometry.Sphere

end
