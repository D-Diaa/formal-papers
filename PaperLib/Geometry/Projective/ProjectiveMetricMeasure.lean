module

public import PaperLib.Geometry.Projective.ProjectiveEmbedding
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.CornerBlock
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Measures, Two-Point Homogeneity, and Zonal Integration on Projective Spaces

Building on `PaperLib.Geometry.Projective.ProjectiveEmbedding`, this module develops the
canonical metric-measure and harmonic-analytic geometry of `TauCeti.RealProjectiveSpace n`
(`ℝℙ^n`), `TauCeti.ComplexProjectiveSpace n` (`ℂℙ^n`), and
`TauCeti.QuaternionicProjectiveSpace n` (`ℍℙ^n`):

1. **Normalized invariant probability measures and two-point homogeneity**:
   Borel `MeasurableSpace` definitions (scoped to `ProjectiveSpaceMetric`, with no global orphan
   instances on upstream `TauCeti` types), pushforward probability measures `realProjectiveMeasure`,
   `complexProjectiveMeasure`, `quaternionicProjectiveMeasure` from `uniformSphereMeasure` on
   `EuclideanSpace ℝ (Fin (n + 1))`, `Fin (2 * (n + 1))`, `Fin (4 * (n + 1))`, and two-point
   homogeneity by measure-preserving isometries extending to linear orthogonal maps on
   `EuclideanSpace ℝ (Fin M)`.
2. **Polar-product sphere integration and zonal integral formulas**:
   polar-product integration on `S^{p+q-1} ⊂ ℝ^p × ℝ^q` (`1 ≤ p`, `1 ≤ q`) and exact zonal
   integral formulas around arbitrary centers on `ℝℙ^n`, `ℂℙ^n`, and `ℍℙ^n`, together with
   explicit distance and ball-volume witnesses on `ℝℙ^1` and `ℂℙ^1`.

All results are proved under standard Lean axioms.

## Main declarations

* `ProjectiveSpaceMetric.realProjectiveMeasurableSpace`,
  `ProjectiveSpaceMetric.complexProjectiveMeasurableSpace`,
  `ProjectiveSpaceMetric.quaternionicProjectiveMeasurableSpace`,
  `ProjectiveSpaceMetric.instBorelSpaceRealProjective`,
  `ProjectiveSpaceMetric.instBorelSpaceComplexProjective`,
  `ProjectiveSpaceMetric.instBorelSpaceQuaternionicProjective`,
  `ProjectiveSpaceMetric.quaternionicRealLinearIsometryEquiv`: scoped Borel measurable structures
  and quaternionic Euclidean identification.
* `ProjectiveSpaceMetric.realProjectiveMeasure`, `ProjectiveSpaceMetric.complexProjectiveMeasure`,
  `ProjectiveSpaceMetric.quaternionicProjectiveMeasure`,
  `ProjectiveSpaceMetric.isProbabilityMeasure_realProjectiveMeasure`,
  `ProjectiveSpaceMetric.isProbabilityMeasure_complexProjectiveMeasure`,
  `ProjectiveSpaceMetric.isProbabilityMeasure_quaternionicProjectiveMeasure`,
  `ProjectiveSpaceMetric.measurePreserving_realAction`,
  `ProjectiveSpaceMetric.measurePreserving_complexSMul`,
  `ProjectiveSpaceMetric.measurePreserving_quaternionicSMul`: invariant probability measures.
* `ProjectiveSpaceMetric.real_exists_orthogonalGroup_pair_eq`,
  `ProjectiveSpaceMetric.complex_exists_unitaryGroup_pair_eq`,
  `ProjectiveSpaceMetric.quaternionic_exists_unitary_pair_eq`,
  `ProjectiveSpaceMetric.real_twoPoint_homogeneous`,
  `ProjectiveSpaceMetric.complex_twoPoint_homogeneous`,
  `ProjectiveSpaceMetric.quaternionic_twoPoint_homogeneous`: two-point transitivity and
  two-point homogeneity with ambient orthogonal extensions.
* `ProjectiveSpaceMetric.integral_sphere_comp_norm_proj`,
  `ProjectiveSpaceMetric.integral_realDist_eq`, `ProjectiveSpaceMetric.integral_complexDist_eq`,
  `ProjectiveSpaceMetric.integral_quaternionicDist_eq`: polar-product sphere integral and zonal
  integration formulas on `ℝℙ^n`, `ℂℙ^n`, and `ℍℙ^n`.
* `ProjectiveSpaceMetric.realDist_orthogonal_rp1`,
  `ProjectiveSpaceMetric.complexProjectiveMeasure_real_closedBall_cp1`: concrete distance and
  closed-ball volume witnesses on `ℝℙ^1` and `ℂℙ^1`.
-/

public section

open Matrix Metric Set Filter MeasureTheory ProbabilityTheory Quaternion
open scoped ENNReal NNReal Quaternion RealInnerProductSpace RightActions Topology

namespace ProjectiveSpaceMetric

noncomputable section

private def idx1 {n : ℕ} (hn : 1 ≤ n) : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩

private lemma zero_ne_idx1 {n : ℕ} (hn : 1 ≤ n) : (0 : Fin (n + 1)) ≠ idx1 hn := by
  intro h; have := congrArg Fin.val h; simp [idx1] at this

/-! ### 1. Normalized Invariant Probability Measures and Two-Point Homogeneity -/

section MeasuresAndHomogeneity

/-- Borel `MeasurableSpace` on `TauCeti.RealProjectiveSpace n` (never a global orphan
instance; activate via `open scoped ProjectiveSpaceMetric`). -/
@[expose, instance_reducible]
def realProjectiveMeasurableSpace (n : ℕ) :
    MeasurableSpace (TauCeti.RealProjectiveSpace n) :=
  borel (TauCeti.RealProjectiveSpace n)

/-- Borel `MeasurableSpace` on `TauCeti.ComplexProjectiveSpace n` (scoped only). -/
@[expose, instance_reducible]
def complexProjectiveMeasurableSpace (n : ℕ) :
    MeasurableSpace (TauCeti.ComplexProjectiveSpace n) :=
  borel (TauCeti.ComplexProjectiveSpace n)

/-- Borel `MeasurableSpace` on `TauCeti.QuaternionicProjectiveSpace n` (scoped only). -/
@[expose, instance_reducible]
def quaternionicProjectiveMeasurableSpace (n : ℕ) :
    MeasurableSpace (TauCeti.QuaternionicProjectiveSpace n) :=
  borel (TauCeti.QuaternionicProjectiveSpace n)

attribute [scoped instance] realProjectiveMeasurableSpace
attribute [scoped instance] complexProjectiveMeasurableSpace
attribute [scoped instance] quaternionicProjectiveMeasurableSpace

/-- Scoped `BorelSpace` instance on `TauCeti.RealProjectiveSpace n` matching
`realProjectiveMeasurableSpace n`. -/
scoped instance instBorelSpaceRealProjective (n : ℕ) :
    BorelSpace (TauCeti.RealProjectiveSpace n) := ⟨rfl⟩

/-- Scoped `BorelSpace` instance on `TauCeti.ComplexProjectiveSpace n` matching
`complexProjectiveMeasurableSpace n`. -/
scoped instance instBorelSpaceComplexProjective (n : ℕ) :
    BorelSpace (TauCeti.ComplexProjectiveSpace n) := ⟨rfl⟩

/-- Scoped `BorelSpace` instance on `TauCeti.QuaternionicProjectiveSpace n` matching
`quaternionicProjectiveMeasurableSpace n`. -/
scoped instance instBorelSpaceQuaternionicProjective (n : ℕ) :
    BorelSpace (TauCeti.QuaternionicProjectiveSpace n) := ⟨rfl⟩

private def quatCoordEquiv (m : ℕ) : Fin m × Fin 4 ≃ Fin (4 * m) :=
  finProdFinEquiv.trans (finCongr (mul_comm m 4))

/-- Canonical real linear isometric equivalence identifying `PiLp 2 (fun _ : Fin m ↦ ℍ)` with
`EuclideanSpace ℝ (Fin (4 * m))`. -/
def quaternionicRealLinearIsometryEquiv (m : ℕ) :
    (PiLp 2 fun _ : Fin m ↦ ℍ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 * m)) where
  toFun v := WithLp.toLp 2 fun k ↦
    Quaternion.linearIsometryEquivTuple (v ((quatCoordEquiv m).symm k).1)
      ((quatCoordEquiv m).symm k).2
  invFun w := WithLp.toLp 2 fun i ↦
    Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 fun a ↦ w (quatCoordEquiv m (i, a)))
  map_add' _ _ := by ext k; simp only [PiLp.add_apply, map_add]
  map_smul' _ _ := by ext k; simp only [PiLp.smul_apply, map_smul, RingHom.id_apply]
  left_inv v := by
    ext i : 1; simp only [Equiv.symm_apply_apply]
    exact Quaternion.linearIsometryEquivTuple.symm_apply_apply (v i)
  right_inv w := by
    ext k
    rcases hp : (quatCoordEquiv m).symm k with ⟨i, a⟩
    have hk : quatCoordEquiv m (i, a) = k := by rw [← hp, Equiv.apply_symm_apply]
    simp only [PiLp.toLp_apply, LinearIsometryEquiv.apply_symm_apply, ← hk, Equiv.symm_apply_apply]
  norm_map' v := by
    have hsq :
        ‖WithLp.toLp 2 (fun k : Fin (4 * m) ↦
          Quaternion.linearIsometryEquivTuple (v ((quatCoordEquiv m).symm k).1)
            ((quatCoordEquiv m).symm k).2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← (quatCoordEquiv m).sum_comp,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hq := congrArg (fun x : ℝ ↦ x ^ 2) (Quaternion.linearIsometryEquivTuple.norm_map (v i))
      rw [PiLp.norm_sq_eq_of_L2] at hq; simpa using hq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Coordinate evaluation of `quaternionicRealLinearIsometryEquiv`. -/
@[simp]
theorem quaternionicRealLinearIsometryEquiv_apply (m : ℕ)
    (v : PiLp 2 fun _ : Fin m ↦ ℍ) (k : Fin (4 * m)) :
    quaternionicRealLinearIsometryEquiv m v k =
      Quaternion.linearIsometryEquivTuple
        (v (finProdFinEquiv.symm (Fin.cast (mul_comm 4 m) k)).1)
        (finProdFinEquiv.symm (Fin.cast (mul_comm 4 m) k)).2 := by
  rfl

/-- Coordinate evaluation of `(quaternionicRealLinearIsometryEquiv m).symm`. -/
@[simp]
theorem quaternionicRealLinearIsometryEquiv_symm_apply (m : ℕ)
    (w : EuclideanSpace ℝ (Fin (4 * m))) (i : Fin m) :
    (quaternionicRealLinearIsometryEquiv m).symm w i =
      Quaternion.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun a : Fin 4 ↦
          w (Fin.cast (mul_comm m 4) (finProdFinEquiv (i, a)))) := by
  rfl

/-- Canonical normalized invariant probability measure on `TauCeti.RealProjectiveSpace n`,
defined as the pushforward of `uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))` along
`TauCeti.RealProjectiveSpace.mk n`. -/
def realProjectiveMeasure (n : ℕ) : Measure (TauCeti.RealProjectiveSpace n) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
    (TauCeti.RealProjectiveSpace.mk n)

/-- Definitional formula for `realProjectiveMeasure n`. -/
theorem realProjectiveMeasure_def (n : ℕ) :
    realProjectiveMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
        (TauCeti.RealProjectiveSpace.mk n) := by rfl

/-- Canonical normalized invariant probability measure on `TauCeti.ComplexProjectiveSpace n`,
defined as the pushforward of `uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (n + 1))))`
along `mk n ∘ (complexEuclideanRealLinearIsometryEquiv (n + 1)).symm`. -/
def complexProjectiveMeasure (n : ℕ) : Measure (TauCeti.ComplexProjectiveSpace n) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (n + 1))))).map
    (TauCeti.ComplexProjectiveSpace.mk n ∘
      (TauCeti.complexEuclideanRealLinearIsometryEquiv (n + 1)).symm.unitSphereIsometryEquiv)

/-- Definitional formula for `complexProjectiveMeasure n`. -/
theorem complexProjectiveMeasure_def (n : ℕ) :
    complexProjectiveMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (n + 1))))).map
        (TauCeti.ComplexProjectiveSpace.mk n ∘
          (TauCeti.complexEuclideanRealLinearIsometryEquiv
            (n + 1)).symm.unitSphereIsometryEquiv) := by rfl

/-- Canonical normalized invariant probability measure on `TauCeti.QuaternionicProjectiveSpace n`,
defined as the pushforward of `uniformSphereMeasure (EuclideanSpace ℝ (Fin (4 * (n + 1))))`
along `mk n ∘ (quaternionicRealLinearIsometryEquiv (n + 1)).symm`. -/
def quaternionicProjectiveMeasure (n : ℕ) : Measure (TauCeti.QuaternionicProjectiveSpace n) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (4 * (n + 1))))).map
    (TauCeti.QuaternionicProjectiveSpace.mk n ∘
      (quaternionicRealLinearIsometryEquiv (n + 1)).symm.unitSphereIsometryEquiv)

/-- Definitional formula for `quaternionicProjectiveMeasure n`. -/
theorem quaternionicProjectiveMeasure_def (n : ℕ) :
    quaternionicProjectiveMeasure n =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (4 * (n + 1))))).map
        (TauCeti.QuaternionicProjectiveSpace.mk n ∘
          (quaternionicRealLinearIsometryEquiv (n + 1)).symm.unitSphereIsometryEquiv) := by rfl

/-- `realProjectiveMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_realProjectiveMeasure (n : ℕ) :
    IsProbabilityMeasure (realProjectiveMeasure n) :=
  (Measure.isProbabilityMeasure_map_iff
    (TauCeti.RealProjectiveSpace.continuous_mk n).measurable.aemeasurable).mpr inferInstance

/-- `complexProjectiveMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_complexProjectiveMeasure (n : ℕ) :
    IsProbabilityMeasure (complexProjectiveMeasure n) := by
  have : Nonempty (Fin (2 * (n + 1))) := ⟨⟨0, by omega⟩⟩
  exact (Measure.isProbabilityMeasure_map_iff
    ((TauCeti.ComplexProjectiveSpace.continuous_mk n).comp
      (TauCeti.complexEuclideanRealLinearIsometryEquiv (n +
        1)).symm.unitSphereIsometryEquiv.continuous
      ).measurable.aemeasurable).mpr inferInstance

/-- `quaternionicProjectiveMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_quaternionicProjectiveMeasure (n : ℕ) :
    IsProbabilityMeasure (quaternionicProjectiveMeasure n) := by
  have : Nonempty (Fin (4 * (n + 1))) := ⟨⟨0, by omega⟩⟩
  exact (Measure.isProbabilityMeasure_map_iff
    ((TauCeti.QuaternionicProjectiveSpace.continuous_mk n).comp
      (quaternionicRealLinearIsometryEquiv (n + 1)).symm.unitSphereIsometryEquiv.continuous
      ).measurable.aemeasurable).mpr inferInstance

attribute [scoped instance] isProbabilityMeasure_realProjectiveMeasure
attribute [scoped instance] isProbabilityMeasure_complexProjectiveMeasure
attribute [scoped instance] isProbabilityMeasure_quaternionicProjectiveMeasure

/-- `O(n + 1)` preserves `realProjectiveMeasure n`. -/
theorem measurePreserving_realAction {n : ℕ} (A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    MeasurePreserving (realAction A) (realProjectiveMeasure n) (realProjectiveMeasure n) := by
  have hcont : Continuous (realAction A) := continuous_realAction A
  refine ⟨hcont.measurable, ?_⟩
  rw [realProjectiveMeasure_def, Measure.map_map hcont.measurable
    (TauCeti.RealProjectiveSpace.continuous_mk n).measurable]
  let eA := Matrix.UnitaryGroup.toLinearIsometryEquiv A
  have hcomp : realAction A ∘ TauCeti.RealProjectiveSpace.mk n =
      TauCeti.RealProjectiveSpace.mk n ∘ (Subtype.map eA fun x hx ↦ by simpa using hx) :=
    funext fun u ↦ by
      rw [Function.comp_apply, Function.comp_apply, realAction_mk]
      congr 1; exact Subtype.ext (LinearIsometryEquiv.coe_smul_unitSphere eA u)
  rw [hcomp, ← Measure.map_map (TauCeti.RealProjectiveSpace.continuous_mk n).measurable
    (eA.continuous.measurable.subtype_map _), LinearIsometryEquiv.map_uniformSphereMeasure]

/-- `U(n + 1)` preserves `complexProjectiveMeasure n`. -/
theorem measurePreserving_complexSMul {n : ℕ} (A : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    MeasurePreserving (fun x : TauCeti.ComplexProjectiveSpace n ↦ A • x)
      (complexProjectiveMeasure n) (complexProjectiveMeasure n) := by
  have hcont : Continuous (fun x : TauCeti.ComplexProjectiveSpace n ↦ A • x) :=
    continuous_const_smul A
  refine ⟨hcont.measurable, ?_⟩
  let e := TauCeti.complexEuclideanRealLinearIsometryEquiv (n + 1)
  let gA : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
    { toLinearEquiv := (Matrix.UnitaryGroup.toLinearIsometryEquiv A).toLinearEquiv.restrictScalars ℝ
      norm_map' := (Matrix.UnitaryGroup.toLinearIsometryEquiv A).norm_map }
  let f : EuclideanSpace ℝ (Fin (2 * (n + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * (n + 1))) :=
    e.symm.trans (gA.trans e)
  rw [complexProjectiveMeasure_def, Measure.map_map hcont.measurable
    ((TauCeti.ComplexProjectiveSpace.continuous_mk n).comp
      e.symm.unitSphereIsometryEquiv.continuous).measurable]
  have hcomp :
      (fun x ↦ A • x) ∘ (TauCeti.ComplexProjectiveSpace.mk n ∘ e.symm.unitSphereIsometryEquiv) =
      (TauCeti.ComplexProjectiveSpace.mk n ∘ e.symm.unitSphereIsometryEquiv) ∘
        (Subtype.map f fun x hx ↦ by simpa using hx) := funext fun u ↦ by
    simp only [Function.comp_apply, TauCeti.ComplexProjectiveSpace.smul_mk]
    congr 1; apply Subtype.ext
    simp only [LinearIsometryEquiv.coe_smul_unitSphere,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, Subtype.map_coe,
      f, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hcomp, ← Measure.map_map ((TauCeti.ComplexProjectiveSpace.continuous_mk n).comp
      e.symm.unitSphereIsometryEquiv.continuous).measurable
    (f.continuous.measurable.subtype_map _), LinearIsometryEquiv.map_uniformSphereMeasure]

/-- `Sp(n + 1)` preserves `quaternionicProjectiveMeasure n`. -/
theorem measurePreserving_quaternionicSMul {n : ℕ}
    (A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ)) :
    MeasurePreserving (fun x : TauCeti.QuaternionicProjectiveSpace n ↦ A • x)
      (quaternionicProjectiveMeasure n) (quaternionicProjectiveMeasure n) := by
  have hcont : Continuous (fun x : TauCeti.QuaternionicProjectiveSpace n ↦ A • x) :=
    continuous_const_smul A
  refine ⟨hcont.measurable, ?_⟩
  let e := quaternionicRealLinearIsometryEquiv (n + 1)
  let f : EuclideanSpace ℝ (Fin (4 * (n + 1))) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 * (n + 1))) :=
    e.symm.trans ((TauCeti.quaternionUnitaryIsometry (Fin (n + 1)) A).trans e)
  rw [quaternionicProjectiveMeasure_def, Measure.map_map hcont.measurable
    ((TauCeti.QuaternionicProjectiveSpace.continuous_mk n).comp
      e.symm.unitSphereIsometryEquiv.continuous).measurable]
  have hcomp :
      (fun x ↦ A • x) ∘
        (TauCeti.QuaternionicProjectiveSpace.mk n ∘ e.symm.unitSphereIsometryEquiv) =
      (TauCeti.QuaternionicProjectiveSpace.mk n ∘ e.symm.unitSphereIsometryEquiv) ∘
        (Subtype.map f fun x hx ↦ by simpa using hx) := funext fun u ↦ by
    simp only [Function.comp_apply, TauCeti.QuaternionicProjectiveSpace.smul_mk]
    congr 1; apply Subtype.ext
    simp [f, TauCeti.coe_quaternionUnitary_smul_sphere,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  rw [hcomp, ← Measure.map_map ((TauCeti.QuaternionicProjectiveSpace.continuous_mk n).comp
      e.symm.unitSphereIsometryEquiv.continuous).measurable
    (f.continuous.measurable.subtype_map _),
    LinearIsometryEquiv.map_uniformSphereMeasure]

private lemma exists_unitaryGroup_apply_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (u v : sphere (0 : EuclideanSpace 𝕜 (Fin m)) 1) :
    ∃ B : Matrix.unitaryGroup (Fin m) 𝕜,
      Matrix.UnitaryGroup.toLinearIsometryEquiv B u.1 = v.1 := by
  obtain ⟨e, he⟩ :=
    MulAction.exists_smul_eq (EuclideanSpace 𝕜 (Fin m) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (Fin m)) u v
  obtain ⟨B, hB⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective e
  refine ⟨B, ?_⟩
  have h := congrArg Subtype.val he
  simpa [hB, LinearIsometryEquiv.coe_smul_unitSphere] using h

private lemma eq_zero_of_sin_eq_zero {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2)
    (hsin : Real.sin θ = 0) : θ = 0 := by
  by_contra hne
  exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne h0 (Ne.symm hne))
    (by linarith [Real.pi_pos])).ne' hsin

private lemma sin_pos_of_ne_zero {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2)
    (hsin : Real.sin θ ≠ 0) : 0 < Real.sin θ :=
  lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])) (Ne.symm hsin)

private lemma real_exists_pair_to_geodesic {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ : TauCeti.RealProjectiveSpace n) :
    ∃ A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ,
      realAction A x₁ = realGeodesicPoint hn 0 ∧
        realAction A x₂ = realGeodesicPoint hn (realDist x₁ x₂) := by
  induction x₁ using TauCeti.RealProjectiveSpace.inductionOn with | h u₁ =>
  obtain ⟨A₁, hA₁⟩ := exists_unitaryGroup_apply_eq u₁ (realGeodesicSphere hn 0)
  have hx₁ : realAction A₁ (TauCeti.RealProjectiveSpace.mk n u₁) = realGeodesicPoint hn 0 := by
    rw [realAction_mk, realGeodesicPoint_def]; congr 1
    exact Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere]; exact hA₁)
  set θ := realDist (TauCeti.RealProjectiveSpace.mk n u₁) x₂
  have hθ0 : 0 ≤ θ := realDist_nonneg _ _
  have hθpi : θ ≤ Real.pi / 2 := realDist_le_pi_div_two _ _
  obtain ⟨u₂, hu₂⟩ := TauCeti.RealProjectiveSpace.mk_surjective n (realAction A₁ x₂)
  set v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    if 0 ≤ u₂.1 0 then u₂ else -u₂
  have hv_mk : TauCeti.RealProjectiveSpace.mk n v = realAction A₁ x₂ := by
    dsimp only [v]; split_ifs <;> simp [hu₂]
  have hv0 : v.1 0 = Real.cos θ := by
    have hdist : realDist (realGeodesicPoint hn 0) (TauCeti.RealProjectiveSpace.mk n v) = θ := by
      rw [hv_mk, ← hx₁, realDist_realAction]
    have hcos := congrArg Real.cos hdist
    rw [cos_realDist, realGeodesicPoint_def, realOverlap_mk] at hcos
    have hinner :
        ⟪(realGeodesicSphere hn 0 : EuclideanSpace ℝ (Fin (n + 1))), v.1⟫ = v.1 0 := by
      simp [realGeodesicSphere_coe, EuclideanSpace.inner_single_left]
    rw [hinner] at hcos
    have hv0_nn : 0 ≤ v.1 0 := by
      dsimp only [v]; split_ifs with h
      · exact h
      · change 0 ≤ -u₂.1 0; linarith
    rwa [abs_of_nonneg hv0_nn] at hcos
  by_cases hsin : Real.sin θ = 0
  · have hθ_zero : θ = 0 := eq_zero_of_sin_eq_zero hθ0 hθpi hsin
    have hx₂_eq : realAction A₁ x₂ = realGeodesicPoint hn 0 := by
      rw [← realDist_eq_zero_iff, ← hx₁, realDist_realAction, realDist_comm]; exact hθ_zero
    exact ⟨A₁, hx₁, by rw [hx₂_eq, hθ_zero]⟩
  · have hsin_pos : 0 < Real.sin θ := sin_pos_of_ne_zero hθ0 hθpi hsin
    let tail : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ v.1 j.succ
    have htail_sq : ‖tail‖ ^ 2 = Real.sin θ ^ 2 := by
      have hv1 : ‖v.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere v, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ] at hv1
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [tail, Real.norm_eq_abs, sq_abs] at hv1 ⊢
      rw [hv0] at hv1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have htail_norm : ‖tail‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp htail_sq
    let w : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨(Real.sin θ)⁻¹ • tail, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le),
          htail_norm, inv_mul_cancel₀ hsin_pos.ne']⟩
    let e0n : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    obtain ⟨B, hB⟩ := exists_unitaryGroup_apply_eq w e0n
    let A₂ : Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
      Matrix.UnitaryGroup.prodBlockSucc ℝ n (1, B)
    refine ⟨A₂ * A₁, ?_, ?_⟩
    · rw [realAction_mul, hx₁, realGeodesicPoint_def, realAction_mk]
      congr 1; apply Subtype.ext; ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, realGeodesicSphere_coe,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero]
      · simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, realGeodesicSphere_coe,
          Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero]
    · rw [realAction_mul, ← hv_mk, realAction_mk, realGeodesicPoint_def]
      congr 1; apply Subtype.ext; ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.succ_lt_succ hn⟩ := zero_ne_idx1 hn
        simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, realGeodesicSphere_coe, hv0, h01,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_succ]
      · have hBj : (B.1 *ᵥ tail.ofLp) j =
            Real.sin θ * (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) j := by
          have h := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin θ * x j) hB
          simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, w, e0n, PiLp.toLp_apply,
            WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left₀ hsin_pos.ne'] at h
          exact h
        have hj_eq : j.succ = ⟨1, Nat.succ_lt_succ hn⟩ ↔ j = ⟨0, hn⟩ := by simp [Fin.ext_iff]
        simp only [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero, zero_mul, zero_add,
          Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ, realGeodesicSphere_coe,
          PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          Fin.succ_ne_zero, ↓reduceIte, mul_zero, hj_eq]
        simpa [tail, Matrix.mulVec, dotProduct, PiLp.single_apply] using hBj

/-- **Two-point transitivity of `O(n + 1)` on `ℝℙ^n`**: any two pairs at equal geodesic distance
are related by an orthogonal matrix. -/
theorem real_exists_orthogonalGroup_pair_eq {n : ℕ}
    {x₁ x₂ y₁ y₂ : TauCeti.RealProjectiveSpace n} (h : realDist x₁ x₂ = realDist y₁ y₂) :
    ∃ A : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, realAction A x₁ = y₁ ∧ realAction A x₂ = y₂ := by
  rcases n with _ | m
  · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    obtain ⟨Ax, hx₁, hx₂⟩ := real_exists_pair_to_geodesic hn x₁ x₂
    obtain ⟨Ay, hy₁, hy₂⟩ := real_exists_pair_to_geodesic hn y₁ y₂
    refine ⟨Ay⁻¹ * Ax, ?_, ?_⟩
    · rw [realAction_mul, hx₁, ← hy₁, ← realAction_mul, inv_mul_cancel, realAction_one]
    · rw [realAction_mul, hx₂, h, ← hy₂, ← realAction_mul, inv_mul_cancel, realAction_one]

/-- **Two-point homogeneity of `ℝℙ^n`** by a measure-preserving isometry extending to a linear
orthogonal map on `EuclideanSpace ℝ (Fin ((n + 1) ^ 2))`. -/
theorem real_twoPoint_homogeneous {n : ℕ} {x₁ x₂ y₁ y₂ : TauCeti.RealProjectiveSpace n}
    (h : realDist x₁ x₂ = realDist y₁ y₂) :
    ∃ (Φ : TauCeti.RealProjectiveSpace n ≃ TauCeti.RealProjectiveSpace n)
      (T : EuclideanSpace ℝ (Fin ((n + 1) ^ 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n + 1) ^ 2))),
      Φ x₁ = y₁ ∧ Φ x₂ = y₂ ∧ (∀ a b, realDist (Φ a) (Φ b) = realDist a b) ∧
        MeasurePreserving Φ (realProjectiveMeasure n) (realProjectiveMeasure n) ∧
        (∀ a, realEmbed n (Φ a) = T (realEmbed n a)) := by
  obtain ⟨A, h₁, h₂⟩ := real_exists_orthogonalGroup_pair_eq h
  refine ⟨⟨realAction A, realAction A⁻¹,
      fun a ↦ by rw [← realAction_mul, inv_mul_cancel, realAction_one],
      fun a ↦ by rw [← realAction_mul, mul_inv_cancel, realAction_one]⟩,
    realEmbedAction A, h₁, h₂, realDist_realAction A, measurePreserving_realAction A,
    realEmbed_realAction A⟩

private lemma complex_exists_pair_to_geodesic {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ : TauCeti.ComplexProjectiveSpace n) :
    ∃ A : Matrix.unitaryGroup (Fin (n + 1)) ℂ,
      A • x₁ = complexGeodesicPoint hn 0 ∧
        A • x₂ = complexGeodesicPoint hn (TauCeti.ComplexProjectiveSpace.fubiniStudyDist x₁ x₂)
          := by
  induction x₁ using TauCeti.ComplexProjectiveSpace.inductionOn with | h u₁ =>
  obtain ⟨A₁, hA₁⟩ := exists_unitaryGroup_apply_eq u₁ (complexGeodesicSphere hn 0)
  have hx₁ : A₁ • TauCeti.ComplexProjectiveSpace.mk n u₁ = complexGeodesicPoint hn 0 := by
    rw [TauCeti.ComplexProjectiveSpace.smul_mk, complexGeodesicPoint_def]; congr 1
    exact Subtype.ext (by rw [LinearIsometryEquiv.coe_smul_unitSphere]; exact hA₁)
  set θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist
    (TauCeti.ComplexProjectiveSpace.mk n u₁) x₂
  have hθ0 : 0 ≤ θ := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_nonneg _ _
  have hθpi : θ ≤ Real.pi / 2 := TauCeti.ComplexProjectiveSpace.fubiniStudyDist_le_pi_div_two _ _
  obtain ⟨u₂, hu₂⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective n (A₁ • x₂)
  let c : sphere (0 : ℂ) 1 :=
    if h0 : u₂.1 0 = 0 then 1
    else ⟨star (u₂.1 0) / (‖u₂.1 0‖ : ℂ), by
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.star_def, RCLike.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]⟩
  let v : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 := c • u₂
  have hv_mk : TauCeti.ComplexProjectiveSpace.mk n v = A₁ • x₂ := by
    rw [TauCeti.ComplexProjectiveSpace.mk_smul, hu₂]
  have hv0 : v.1 0 = (Real.cos θ : ℂ) := by
    have hdist : TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0)
        (TauCeti.ComplexProjectiveSpace.mk n v) = θ := by
      rw [hv_mk, ← hx₁, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul]
    have hcos := congrArg Real.cos hdist
    rw [TauCeti.ComplexProjectiveSpace.cos_fubiniStudyDist, complexGeodesicPoint_def,
      TauCeti.ComplexProjectiveSpace.innerNorm_mk] at hcos
    have hinner :
        inner ℂ (complexGeodesicSphere hn 0 : EuclideanSpace ℂ (Fin (n + 1))) v.1 = v.1 0 := by
      simp [complexGeodesicSphere_coe, EuclideanSpace.inner_single_left]
    rw [hinner] at hcos
    have hv0_eq : v.1 0 = (‖u₂.1 0‖ : ℂ) := by
      dsimp only [v, c]
      split_ifs with h0
      · simp [h0]
      · simp only [TauCeti.Sphere.coe_sphere_smul, PiLp.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, Complex.star_def, RCLike.conj_mul]
        have hn0 : (‖u₂.1 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
        field_simp [hn0]; norm_cast
    have hnorm_v0 : ‖v.1 0‖ = ‖u₂.1 0‖ := by
      rw [hv0_eq, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hv0_eq, ← hnorm_v0, hcos]
  by_cases hsin : Real.sin θ = 0
  · have hθ_zero : θ = 0 := eq_zero_of_sin_eq_zero hθ0 hθpi hsin
    have hx₂_eq : A₁ • x₂ = complexGeodesicPoint hn 0 := by
      rw [← TauCeti.ComplexProjectiveSpace.fubiniStudyDist_eq_zero_iff, ← hx₁,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul,
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist_comm]
      exact hθ_zero
    exact ⟨A₁, hx₁, by rw [hx₂_eq, hθ_zero]⟩
  · have hsin_pos : 0 < Real.sin θ := sin_pos_of_ne_zero hθ0 hθpi hsin
    let tail : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun j ↦ v.1 j.succ
    have htail_sq : ‖tail‖ ^ 2 = Real.sin θ ^ 2 := by
      have hv1 : ‖v.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere v, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ] at hv1
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [tail] at hv1 ⊢
      rw [hv0, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hv1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have htail_norm : ‖tail‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp htail_sq
    let w : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      ⟨((Real.sin θ : ℂ))⁻¹ • tail, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hsin_pos.le, htail_norm, inv_mul_cancel₀ hsin_pos.ne']⟩
    let e0n : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp⟩
    obtain ⟨B, hB⟩ := exists_unitaryGroup_apply_eq w e0n
    let A₂ : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
      Matrix.UnitaryGroup.prodBlockSucc ℂ n (1, B)
    refine ⟨A₂ * A₁, ?_, ?_⟩
    · rw [mul_smul, hx₁, complexGeodesicPoint_def, TauCeti.ComplexProjectiveSpace.smul_mk]
      congr 1; apply Subtype.ext; ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, complexGeodesicSphere_coe,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero]
      · simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, complexGeodesicSphere_coe,
          Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero]
    · rw [mul_smul, ← hv_mk, TauCeti.ComplexProjectiveSpace.smul_mk, complexGeodesicPoint_def]
      congr 1; apply Subtype.ext; ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.succ_lt_succ hn⟩ := zero_ne_idx1 hn
        simp [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, complexGeodesicSphere_coe, hv0, h01,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_zero,
          Matrix.UnitaryGroup.prodBlockSucc_apply_zero_succ]
      · have hBj : (B.1 *ᵥ tail.ofLp) j =
            (Real.sin θ : ℂ) * (EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ)) j := by
          have h := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ (Real.sin θ : ℂ) * x j) hB
          have hsne : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
          simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, w, e0n, PiLp.toLp_apply,
            WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
            mul_inv_cancel_left₀ hsne] at h
          exact h
        have hj_eq : j.succ = ⟨1, Nat.succ_lt_succ hn⟩ ↔ j = ⟨0, hn⟩ := by simp [Fin.ext_iff]
        simp only [A₂, LinearIsometryEquiv.coe_smul_unitSphere,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_succ, Matrix.UnitaryGroup.prodBlockSucc_apply_succ_zero, zero_mul, zero_add,
          Matrix.UnitaryGroup.prodBlockSucc_apply_succ_succ, complexGeodesicSphere_coe,
          PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
          Fin.succ_ne_zero, ↓reduceIte, mul_zero, hj_eq]
        simpa [tail, Matrix.mulVec, dotProduct, PiLp.single_apply] using hBj

/-- **Two-point transitivity of `U(n + 1)` on `ℂℙ^n`**. -/
theorem complex_exists_unitaryGroup_pair_eq {n : ℕ}
    {x₁ x₂ y₁ y₂ : TauCeti.ComplexProjectiveSpace n}
    (h : TauCeti.ComplexProjectiveSpace.fubiniStudyDist x₁ x₂ =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist y₁ y₂) :
    ∃ A : Matrix.unitaryGroup (Fin (n + 1)) ℂ, A • x₁ = y₁ ∧ A • x₂ = y₂ := by
  rcases n with _ | m
  · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    obtain ⟨Ax, hx₁, hx₂⟩ := complex_exists_pair_to_geodesic hn x₁ x₂
    obtain ⟨Ay, hy₁, hy₂⟩ := complex_exists_pair_to_geodesic hn y₁ y₂
    refine ⟨Ay⁻¹ * Ax, ?_, ?_⟩
    · rw [mul_smul, hx₁, ← hy₁, inv_smul_smul]
    · rw [mul_smul, hx₂, h, ← hy₂, inv_smul_smul]

/-- **Two-point homogeneity of `ℂℙ^n`** by a measure-preserving isometry extending to a linear
orthogonal map on `EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))`. -/
theorem complex_twoPoint_homogeneous {n : ℕ} {x₁ x₂ y₁ y₂ : TauCeti.ComplexProjectiveSpace n}
    (h : TauCeti.ComplexProjectiveSpace.fubiniStudyDist x₁ x₂ =
      TauCeti.ComplexProjectiveSpace.fubiniStudyDist y₁ y₂) :
    ∃ (Φ : TauCeti.ComplexProjectiveSpace n ≃ TauCeti.ComplexProjectiveSpace n)
      (T : EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (2 * (n + 1) ^ 2))),
      Φ x₁ = y₁ ∧ Φ x₂ = y₂ ∧
        (∀ a b, TauCeti.ComplexProjectiveSpace.fubiniStudyDist (Φ a) (Φ b) =
          TauCeti.ComplexProjectiveSpace.fubiniStudyDist a b) ∧
        MeasurePreserving Φ (complexProjectiveMeasure n) (complexProjectiveMeasure n) ∧
        (∀ a, complexEmbed n (Φ a) = T (complexEmbed n a)) := by
  obtain ⟨A, h₁, h₂⟩ := complex_exists_unitaryGroup_pair_eq h
  refine ⟨MulAction.toPerm A, complexEmbedAction A, h₁, h₂,
    TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul A,
    measurePreserving_complexSMul A, complexEmbed_smul A⟩

private lemma quaternionic_exists_pair_to_geodesic {n : ℕ} (hn : 1 ≤ n)
    (x₁ x₂ : TauCeti.QuaternionicProjectiveSpace n) :
    ∃ A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ),
      A • x₁ = quaternionicGeodesicPoint hn 0 ∧
        A • x₂ = quaternionicGeodesicPoint hn (quaternionicDist x₁ x₂) := by
  classical
  induction x₁ using TauCeti.QuaternionicProjectiveSpace.inductionOn with | h u₁ =>
  obtain ⟨A₁₀, hA₁₀⟩ :=
    TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (0 : Fin (n + 1))
      (norm_eq_of_mem_sphere u₁)
  let A₁ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) := A₁₀⁻¹
  have hx₁ : A₁ • TauCeti.QuaternionicProjectiveSpace.mk n u₁ =
      quaternionicGeodesicPoint hn 0 := by
    rw [TauCeti.QuaternionicProjectiveSpace.smul_mk, quaternionicGeodesicPoint_def]
    congr 1; apply Subtype.ext
    rw [TauCeti.coe_quaternionUnitary_smul_sphere, ← hA₁₀,
      ← Function.comp_apply (f := TauCeti.quaternionUnitaryIsometry (Fin (n + 1)) A₁),
      ← LinearIsometryEquiv.coe_mul, ← map_mul, inv_mul_cancel, map_one,
      LinearIsometryEquiv.coe_one, id_eq]
    ext k : 1
    simp [quaternionicGeodesicSphere_coe, Pi.single_apply]
  set θ := quaternionicDist (TauCeti.QuaternionicProjectiveSpace.mk n u₁) x₂
  have hθ0 : 0 ≤ θ := quaternionicDist_nonneg _ _
  have hθpi : θ ≤ Real.pi / 2 := quaternionicDist_le_pi_div_two _ _
  obtain ⟨u₂, hu₂⟩ := TauCeti.QuaternionicProjectiveSpace.mk_surjective n (A₁ • x₂)
  let q : sphere (0 : ℍ) 1 :=
    if h0 : u₂.1 0 = 0 then 1
    else ⟨(‖u₂.1 0‖⁻¹ : ℝ) • star (u₂.1 0), by
      rw [mem_sphere_zero_iff_norm, norm_smul, Quaternion.norm_star,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩
  let v : sphere (0 : PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) 1 := u₂ <• q
  have hv_mk : TauCeti.QuaternionicProjectiveSpace.mk n v = A₁ • x₂ := by
    rw [TauCeti.QuaternionicProjectiveSpace.mk_op_smul, hu₂]
  have hv0 : v.1 0 = (Real.cos θ : ℍ) := by
    have hdist : quaternionicDist (quaternionicGeodesicPoint hn 0)
        (TauCeti.QuaternionicProjectiveSpace.mk n v) = θ := by
      rw [hv_mk, ← hx₁, quaternionicDist_smul]
    have hcos := congrArg Real.cos hdist
    rw [cos_quaternionicDist, quaternionicGeodesicPoint_def, quaternionicOverlap_mk] at hcos
    have hsum : ∑ i : Fin (n + 1), star ((quaternionicGeodesicSphere hn 0).1 i) * v.1 i =
      v.1 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [quaternionicGeodesicSphere_coe]
      · intro k _ hk0; simp [quaternionicGeodesicSphere_coe, hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hcos
    have hv0_eq : v.1 0 = (‖u₂.1 0‖ : ℍ) := by
      change u₂.1 0 * (q : ℍ) = (‖u₂.1 0‖ : ℍ)
      dsimp only [q]
      split_ifs with h0
      · simp [h0]
      · rw [mul_smul_comm, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq,
          ← Quaternion.coe_mul_eq_smul, ← Quaternion.coe_mul]
        congr 1; field_simp [norm_ne_zero_iff.mpr h0]
    have hnorm_v0 : ‖v.1 0‖ = ‖u₂.1 0‖ := by
      rw [hv0_eq, Quaternion.norm_coe, Real.norm_of_nonneg (norm_nonneg _)]
    rw [hv0_eq, ← hnorm_v0, hcos]
  by_cases hsin : Real.sin θ = 0
  · have hθ_zero : θ = 0 := eq_zero_of_sin_eq_zero hθ0 hθpi hsin
    have hx₂_eq : A₁ • x₂ = quaternionicGeodesicPoint hn 0 := by
      rw [← quaternionicDist_eq_zero_iff, ← hx₁, quaternionicDist_smul, quaternionicDist_comm]
      exact hθ_zero
    exact ⟨A₁, hx₁, by rw [hx₂_eq, hθ_zero]⟩
  · have hsin_pos : 0 < Real.sin θ := sin_pos_of_ne_zero hθ0 hθpi hsin
    let tail : PiLp 2 fun _ : Fin n ↦ ℍ := WithLp.toLp 2 fun j ↦ v.1 j.succ
    have htail_sq : ‖tail‖ ^ 2 = Real.sin θ ^ 2 := by
      have hv1 : ‖v.1‖ ^ 2 = 1 := by rw [norm_eq_of_mem_sphere v, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ] at hv1
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [tail] at hv1 ⊢
      rw [hv0, Quaternion.norm_coe, Real.norm_eq_abs, sq_abs] at hv1
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have htail_norm : ‖tail‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp htail_sq
    let w : PiLp 2 fun _ : Fin n ↦ ℍ := (Real.sin θ)⁻¹ • tail
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), htail_norm,
        inv_mul_cancel₀ hsin_pos.ne']
    obtain ⟨B₀, hB₀⟩ :=
      TauCeti.exists_quaternionUnitaryIsometry_apply_single_eq (⟨0, hn⟩ : Fin n) hw_norm
    let B : unitary (Matrix (Fin n) (Fin n) ℍ) := B₀⁻¹
    have hB : TauCeti.quaternionUnitaryIsometry (Fin n) B w =
        WithLp.toLp 2 (Pi.single (M := fun _ : Fin n ↦ ℍ) ⟨0, hn⟩ (1 : ℍ)) := by
      rw [← hB₀, ← Function.comp_apply (f := TauCeti.quaternionUnitaryIsometry (Fin n) B),
        ← LinearIsometryEquiv.coe_mul, ← map_mul, inv_mul_cancel, map_one,
        LinearIsometryEquiv.coe_one, id_eq]
    let A₂ : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ) :=
      Matrix.unitaryProdBlockSucc ℍ n (1, B)
    refine ⟨A₂ * A₁, ?_, ?_⟩
    · rw [mul_smul, hx₁, quaternionicGeodesicPoint_def, TauCeti.QuaternionicProjectiveSpace.smul_mk]
      congr 1; apply Subtype.ext; ext k : 1
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp [A₂, TauCeti.coe_quaternionUnitary_smul_sphere,
          TauCeti.quaternionUnitaryIsometry_apply, quaternionicGeodesicSphere_coe,
          Matrix.unitaryProdBlockSucc_apply_zero_zero]
      · simp [A₂, TauCeti.coe_quaternionUnitary_smul_sphere,
          TauCeti.quaternionUnitaryIsometry_apply, quaternionicGeodesicSphere_coe,
          Matrix.unitaryProdBlockSucc_apply_succ_zero]
    · rw [mul_smul, ← hv_mk, TauCeti.QuaternionicProjectiveSpace.smul_mk,
        quaternionicGeodesicPoint_def]
      congr 1; apply Subtype.ext; ext k : 1
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · have h01 : (0 : Fin (n + 1)) ≠ ⟨1, Nat.succ_lt_succ hn⟩ := zero_ne_idx1 hn
        simp [A₂, TauCeti.coe_quaternionUnitary_smul_sphere,
          TauCeti.quaternionUnitaryIsometry_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          quaternionicGeodesicSphere_coe, hv0, h01,
          Matrix.unitaryProdBlockSucc_apply_zero_zero, Matrix.unitaryProdBlockSucc_apply_zero_succ,
          ← Quaternion.coe_mul_eq_smul]
      · have hBj : (B.1 *ᵥ tail.ofLp) j =
            Real.sin θ • (Pi.single (M := fun _ : Fin n ↦ ℍ) ⟨0, hn⟩ (1 : ℍ)) j := by
          have h := congrArg (fun x : PiLp 2 (fun _ : Fin n ↦ ℍ) ↦ Real.sin θ • x j) hB
          simp only [TauCeti.quaternionUnitaryIsometry_apply, w, PiLp.toLp_apply,
            WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply,
            smul_inv_smul₀ hsin_pos.ne'] at h
          exact h
        have hj_eq : j.succ = ⟨1, Nat.succ_lt_succ hn⟩ ↔ j = ⟨0, hn⟩ := by simp [Fin.ext_iff]
        simp only [A₂, TauCeti.coe_quaternionUnitary_smul_sphere,
          TauCeti.quaternionUnitaryIsometry_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
          Matrix.unitaryProdBlockSucc_apply_succ_zero, zero_mul, zero_add,
          Matrix.unitaryProdBlockSucc_apply_succ_succ, quaternionicGeodesicSphere_coe,
          PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, Pi.single_apply, Fin.succ_ne_zero,
          ↓reduceIte, smul_zero, hj_eq]
        simpa [tail, Matrix.mulVec, dotProduct, Pi.single_apply] using hBj

/-- **Two-point transitivity of `Sp(n + 1)` on `ℍℙ^n`**. -/
theorem quaternionic_exists_unitary_pair_eq {n : ℕ}
    {x₁ x₂ y₁ y₂ : TauCeti.QuaternionicProjectiveSpace n}
    (h : quaternionicDist x₁ x₂ = quaternionicDist y₁ y₂) :
    ∃ A : unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) ℍ), A • x₁ = y₁ ∧ A • x₂ = y₂ := by
  rcases n with _ | m
  · exact ⟨1, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · have hn : 1 ≤ m + 1 := Nat.succ_pos m
    obtain ⟨Ax, hx₁, hx₂⟩ := quaternionic_exists_pair_to_geodesic hn x₁ x₂
    obtain ⟨Ay, hy₁, hy₂⟩ := quaternionic_exists_pair_to_geodesic hn y₁ y₂
    refine ⟨Ay⁻¹ * Ax, ?_, ?_⟩
    · rw [mul_smul, hx₁, ← hy₁, inv_smul_smul]
    · rw [mul_smul, hx₂, h, ← hy₂, inv_smul_smul]

/-- **Two-point homogeneity of `ℍℙ^n`** by a measure-preserving isometry extending to a linear
orthogonal map on `EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))`. -/
theorem quaternionic_twoPoint_homogeneous {n : ℕ}
    {x₁ x₂ y₁ y₂ : TauCeti.QuaternionicProjectiveSpace n}
    (h : quaternionicDist x₁ x₂ = quaternionicDist y₁ y₂) :
    ∃ (Φ : TauCeti.QuaternionicProjectiveSpace n ≃ TauCeti.QuaternionicProjectiveSpace n)
      (T : EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2)) ≃ₗᵢ[ℝ]
        EuclideanSpace ℝ (Fin (4 * (n + 1) ^ 2))),
      Φ x₁ = y₁ ∧ Φ x₂ = y₂ ∧ (∀ a b, quaternionicDist (Φ a) (Φ b) = quaternionicDist a b) ∧
        MeasurePreserving Φ (quaternionicProjectiveMeasure n) (quaternionicProjectiveMeasure n) ∧
        (∀ a, quaternionicEmbed n (Φ a) = T (quaternionicEmbed n a)) := by
  obtain ⟨A, h₁, h₂⟩ := quaternionic_exists_unitary_pair_eq h
  refine ⟨MulAction.toPerm A, quaternionicEmbedAction A, h₁, h₂, quaternionicDist_smul A,
    measurePreserving_quaternionicSMul A, quaternionicEmbed_smul A⟩

end MeasuresAndHomogeneity

/-! ### 2. Polar-Product Sphere Integral and Unified Zonal Integral Formulas -/

section ZonalIntegration

/-- **Polar-product sphere integral on `S^{p+q-1} ⊂ ℝ^p × ℝ^q`** (`1 ≤ p`, `1 ≤ q`):
for every measurable function `g : ℝ → ℝ`,
`∫ u, g ‖proj₁ u‖ ∂σ =
  (2 Γ((p+q)/2) / (Γ(p/2) Γ(q/2))) ∫₀^{π/2} g(cos θ) sin^{q-1} θ cos^{p-1} θ`. -/
theorem integral_sphere_comp_norm_proj {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {g : ℝ → ℝ} (hg_meas : Measurable g) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (p + q))) 1,
        g ‖WithLp.toLp 2 (fun i : Fin p ↦ u.1 (Fin.castAdd q i))‖
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (p + q))) =
      (2 * Real.Gamma (((p + q : ℕ) : ℝ) / 2) /
          (Real.Gamma ((p : ℝ) / 2) * Real.Gamma ((q : ℝ) / 2))) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          g (Real.cos θ) * Real.sin θ ^ (q - 1) * Real.cos θ ^ (p - 1) := by
  let s : Finset (Fin (p + q)) := Finset.univ.image (Fin.castAdd q)
  have hs_card : s.card = p := by
    rw [Finset.card_image_of_injective _ (Fin.castAdd_injective p q), Finset.card_fin]
  have hsc_card : sᶜ.card = q := by
    have h := Finset.card_compl s; rw [Fintype.card_fin, hs_card] at h; omega
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  let T : sphere (0 : EuclideanSpace ℝ (Fin (p + q))) 1 → ℝ := fun u ↦ ∑ k ∈ s, (u.1 k) ^ 2
  have hT_meas : Measurable T := by unfold T; fun_prop
  have hT_eq : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (p + q))) 1,
      ‖WithLp.toLp 2 (fun i : Fin p ↦ u.1 (Fin.castAdd q i))‖ = Real.sqrt (T u) := fun u ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    congr 1; simp only [T, s, Finset.sum_image (fun _ _ _ _ h ↦ Fin.castAdd_injective p q h),
      Real.norm_eq_abs, sq_abs]
  have hlaw := TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne
  rw [hs_card, hsc_card] at hlaw
  have hp_pos : (0 : ℝ) < (p : ℝ) / 2 := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) / 2 := by positivity
  have h_ae : AEStronglyMeasurable (fun t : ℝ ↦ g (Real.sqrt t))
      (betaMeasure ((p : ℝ) / 2) ((q : ℝ) / 2)) :=
    (hg_meas.comp Real.continuous_sqrt.measurable).aestronglyMeasurable
  simp_rw [hT_eq]
  rw [← integral_map (f := fun t ↦ g (Real.sqrt t)) hT_meas.aemeasurable (hlaw ▸ h_ae), hlaw,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul hp_pos hq_pos, smul_eq_mul]
  let φ : ℝ → ℝ := fun θ ↦ Real.cos θ ^ 2
  let φ' : ℝ → ℝ := fun θ ↦ -2 * Real.cos θ * Real.sin θ
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt φ (φ' θ) (Ioo 0 (Real.pi / 2)) θ := fun θ _ ↦ by
    convert ((Real.hasDerivAt_cos θ).pow 2).hasDerivWithinAt (s := Ioo 0 (Real.pi / 2)) using 1
    dsimp only [φ']; ring
  have hinj : InjOn φ (Ioo (0 : ℝ) (Real.pi / 2)) := fun θ₁ h₁ θ₂ h₂ heq ↦ by
    have hc1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h₁.1], h₁.2⟩
    have hc2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h₂.1], h₂.2⟩
    exact Real.injOn_cos ⟨h₁.1.le, by linarith [Real.pi_pos, h₁.2]⟩
      ⟨h₂.1.le, by linarith [Real.pi_pos, h₂.2]⟩ ((sq_eq_sq₀ hc1.le hc2.le).mp heq)
  have himg : φ '' Ioo (0 : ℝ) (Real.pi / 2) = Ioo (0 : ℝ) 1 := by
    ext t; constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hc0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
      have hs0 : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
      exact ⟨sq_pos_of_pos hc0, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨Real.arccos (Real.sqrt t),
        ⟨Real.arccos_pos.mpr (by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact ht1),
         Real.arccos_lt_pi_div_two.mpr (Real.sqrt_pos.mpr ht0)⟩, ?_⟩
      dsimp only [φ]
      rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg t])
        (Real.sqrt_le_one.mpr ht1.le), Real.sq_sqrt ht0.le]
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (fun t : ℝ ↦ (t ^ ((p : ℝ) / 2 - 1) * (1 - t) ^ ((q : ℝ) / 2 - 1)) • g (Real.sqrt t))
  rw [himg] at hsub; rw [hsub]
  have hcongr :
      ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          |φ' θ| • ((φ θ ^ ((p : ℝ) / 2 - 1) * (1 - φ θ) ^ ((q : ℝ) / 2 - 1)) •
            g (Real.sqrt (φ θ))) =
        ∫ θ in Ioo (0 : ℝ) (Real.pi / 2),
          (2 : ℝ) * (g (Real.cos θ) * Real.sin θ ^ (q - 1) * Real.cos θ ^ (p - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
    have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])
    have habs : |φ' θ| = 2 * Real.cos θ * Real.sin θ := by
      dsimp only [φ']
      rw [show -2 * Real.cos θ * Real.sin θ = -(2 * Real.cos θ * Real.sin θ) by ring, abs_neg,
        abs_of_pos (by positivity)]
    have h1sub : 1 - φ θ = Real.sin θ ^ 2 := by dsimp only [φ]; linarith [Real.sin_sq_add_cos_sq θ]
    have hcp : (Real.cos θ ^ 2) ^ ((p : ℝ) / 2 - 1) * Real.cos θ = Real.cos θ ^ (p - 1) := by
      rw [← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hc.le, ← Real.rpow_add_one hc.ne',
        ← Real.rpow_natCast (Real.cos θ) (p - 1), Nat.cast_sub hp]; congr 1; push_cast; ring
    have hsq : (Real.sin θ ^ 2) ^ ((q : ℝ) / 2 - 1) * Real.sin θ = Real.sin θ ^ (q - 1) := by
      rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_mul hs.le, ← Real.rpow_add_one hs.ne',
        ← Real.rpow_natCast (Real.sin θ) (q - 1), Nat.cast_sub hq]; congr 1; push_cast; ring
    simp only [smul_eq_mul, habs, h1sub, φ, Real.sqrt_sq hc.le]
    calc 2 * Real.cos θ * Real.sin θ *
          ((Real.cos θ ^ 2) ^ ((p : ℝ) / 2 - 1) * (Real.sin θ ^ 2) ^ ((q : ℝ) / 2 - 1) *
            g (Real.cos θ))
        = 2 * (g (Real.cos θ) * ((Real.sin θ ^ 2) ^ ((q : ℝ) / 2 - 1) * Real.sin θ) *
            ((Real.cos θ ^ 2) ^ ((p : ℝ) / 2 - 1) * Real.cos θ)) := by ring
      _ = 2 * (g (Real.cos θ) * Real.sin θ ^ (q - 1) * Real.cos θ ^ (p - 1)) := by rw [hcp, hsq]
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2), ← mul_assoc]
  congr 1
  rw [ProbabilityTheory.beta, Nat.cast_add, add_div]
  have hgp : Real.Gamma ((p : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hp_pos).ne'
  have hgq : Real.Gamma ((q : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hq_pos).ne'
  have hgpq : Real.Gamma ((p : ℝ) / 2 + (q : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos hp_pos hq_pos)).ne'
  field_simp [hgp, hgq, hgpq]

private lemma integral_shift_of_mp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → α} (hφ : MeasurePreserving φ μ μ) {d : α → α → ℝ} {y x₀ : α}
    (hdy : φ x₀ = y) (hd : ∀ x, d (φ x₀) (φ x) = d x₀ x) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable (fun x ↦ f (d y x)) μ) :
    ∫ x, f (d y x) ∂μ = ∫ x, f (d x₀ x) ∂μ := by
  conv_lhs => rw [← hφ.map_eq]
  rw [integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [← hdy, hd]

private def sphereCongr {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    sphere (0 : EuclideanSpace ℝ (Fin m₁)) 1 → sphere (0 : EuclideanSpace ℝ (Fin m₂)) 1 :=
  Subtype.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)) fun x hx ↦ by simpa using hx

private lemma integral_uniformSphere_congrLeft {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {φ : sphere (0 : EuclideanSpace ℝ (Fin m₂)) 1 → ℝ} (hφ : Measurable φ) :
    ∫ u, φ u ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m₂)) =
      ∫ u, φ (sphereCongr h u)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m₁)) := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr h)
  have hmap := e.map_uniformSphereMeasure
  rw [← hmap, integral_map (e.continuous.measurable.subtype_map _).aemeasurable
    (by rw [hmap]; exact hφ.aestronglyMeasurable)]
  rfl

/-- **Zonal integral formula on `ℝℙ^n`** (`1 ≤ n`, `D = n`, `α = (n - 2) / 2`, `β = -1 / 2`)
around any center `y : TauCeti.RealProjectiveSpace n`. -/
theorem integral_realDist_eq {n : ℕ} (hn : 1 ≤ n) (y : TauCeti.RealProjectiveSpace n)
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ x, f (realDist y x) ∂realProjectiveMeasure n =
      (2 * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2) /
          (Real.Gamma (1 / 2) * Real.Gamma ((n : ℝ) / 2))) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2), f θ * Real.sin θ ^ (n - 1) := by
  obtain ⟨A, hy, _⟩ := real_exists_orthogonalGroup_pair_eq
    (x₁ := realGeodesicPoint hn 0) (x₂ := realGeodesicPoint hn 0) (y₁ := y) (y₂ := y) (by simp)
  rw [integral_shift_of_mp (measurePreserving_realAction A) hy (realDist_realAction A _)
    (hf_meas.comp (continuous_realDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable,
    realProjectiveMeasure_def]
  have hcomp_meas : AEStronglyMeasurable (fun x ↦ f (realDist (realGeodesicPoint hn 0) x))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (n + 1)))).map
        (TauCeti.RealProjectiveSpace.mk n)) :=
    (hf_meas.comp (continuous_realDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  rw [integral_map (TauCeti.RealProjectiveSpace.continuous_mk n).measurable.aemeasurable hcomp_meas]
  rw [integral_uniformSphere_congrLeft (add_comm 1 n)
    (φ := fun u ↦ f (realDist (realGeodesicPoint hn 0) (TauCeti.RealProjectiveSpace.mk n u)))
    (hf_meas.comp (continuous_realDist.comp
      (continuous_const.prodMk (TauCeti.RealProjectiveSpace.continuous_mk n))).measurable)]
  let g : ℝ → ℝ := fun t ↦ f (Real.arccos t)
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (1 + n))) 1 ↦
      f (realDist (realGeodesicPoint hn 0)
        (TauCeti.RealProjectiveSpace.mk n (sphereCongr (add_comm 1 n) u)))) =
      fun u ↦ g ‖WithLp.toLp 2 (fun i : Fin 1 ↦ u.1 (Fin.castAdd n i))‖ := by
    funext u; dsimp only [g]; rw [realGeodesicPoint_def, realDist_mk]; congr 2
    have hinner :
        ⟪(realGeodesicSphere hn 0 : EuclideanSpace ℝ (Fin (n + 1))),
          (sphereCongr (add_comm 1 n) u).1⟫ = u.1 (Fin.castAdd n 0) := by
      simp only [sphereCongr, Subtype.map_coe, realGeodesicSphere_coe, Real.cos_zero,
        Real.sin_zero, one_smul, zero_smul, add_zero, EuclideanSpace.inner_single_left,
        RCLike.conj_to_real, one_mul, LinearIsometryEquiv.piLpCongrLeft_apply]
      congr 1
    rw [hinner, PiLp.norm_eq_of_L2, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
  rw [hfun, integral_sphere_comp_norm_proj (g := g) le_rfl hn
    (hf_meas.comp Real.continuous_arccos.measurable)]
  rw [show ((1 + n : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  simp only [g, Nat.sub_self, pow_zero, mul_one,
    Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])]

/-- **Zonal integral formula on `ℂℙ^n`** (`1 ≤ n`, `D = 2n`, `α = n - 1`, `β = 0`)
around any center `y : TauCeti.ComplexProjectiveSpace n`. -/
theorem integral_complexDist_eq {n : ℕ} (hn : 1 ≤ n) (y : TauCeti.ComplexProjectiveSpace n)
    {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ x, f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x) ∂complexProjectiveMeasure n =
      (2 * (n : ℝ)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          f θ * Real.sin θ ^ (2 * n - 1) * Real.cos θ := by
  obtain ⟨A, hy, _⟩ := complex_exists_unitaryGroup_pair_eq
    (x₁ := complexGeodesicPoint hn 0) (x₂ := complexGeodesicPoint hn 0)
    (y₁ := y) (y₂ := y) (by simp [TauCeti.ComplexProjectiveSpace.fubiniStudyDist_self])
  rw [integral_shift_of_mp (measurePreserving_complexSMul A) hy
    (TauCeti.ComplexProjectiveSpace.fubiniStudyDist_smul A _)
    (hf_meas.comp (TauCeti.ComplexProjectiveSpace.continuous_fubiniStudyDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable,
    complexProjectiveMeasure_def]
  let ec := TauCeti.complexEuclideanRealLinearIsometryEquiv (n + 1)
  have hmk_cont :
      Continuous (TauCeti.ComplexProjectiveSpace.mk n ∘ ec.symm.unitSphereIsometryEquiv) :=
    (TauCeti.ComplexProjectiveSpace.continuous_mk n).comp ec.symm.unitSphereIsometryEquiv.continuous
  have hcomp_meas : AEStronglyMeasurable
      (fun x ↦ f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0) x))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (2 * (n + 1))))).map
        (TauCeti.ComplexProjectiveSpace.mk n ∘ ec.symm.unitSphereIsometryEquiv)) :=
    (hf_meas.comp (TauCeti.ComplexProjectiveSpace.continuous_fubiniStudyDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  rw [integral_map hmk_cont.measurable.aemeasurable hcomp_meas]
  have hdim : 2 + 2 * n = 2 * (n + 1) := by omega
  rw [integral_uniformSphere_congrLeft hdim
    (φ := fun u ↦ f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0)
      ((TauCeti.ComplexProjectiveSpace.mk n ∘ ec.symm.unitSphereIsometryEquiv) u)))
    (hf_meas.comp (TauCeti.ComplexProjectiveSpace.continuous_fubiniStudyDist.comp
      (continuous_const.prodMk hmk_cont)).measurable)]
  let idxEquiv : Fin (2 + 2 * n) ≃ Fin (2 * (n + 1)) := finCongr hdim
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ idxEquiv
  let g : ℝ → ℝ := fun t ↦ f (Real.arccos t)
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (2 + 2 * n))) 1 ↦
      f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist (complexGeodesicPoint hn 0)
        ((TauCeti.ComplexProjectiveSpace.mk n ∘ ec.symm.unitSphereIsometryEquiv)
          (sphereCongr hdim u)))) =
      fun u ↦ g ‖WithLp.toLp 2 (fun i : Fin 2 ↦ u.1 (Fin.castAdd (2 * n) i))‖ := by
    funext u; dsimp only [g, Function.comp_apply]
    rw [complexGeodesicPoint_def, TauCeti.ComplexProjectiveSpace.fubiniStudyDist_def,
      TauCeti.ComplexProjectiveSpace.innerNorm_mk]
    congr 2
    have hinner :
        inner ℂ (complexGeodesicSphere hn 0 : EuclideanSpace ℂ (Fin (n + 1)))
          (ec.symm.unitSphereIsometryEquiv (sphereCongr hdim u) : EuclideanSpace ℂ (Fin (n + 1))) =
        (ec.symm (e u.1)) 0 := by
      simp [sphereCongr, e, idxEquiv, complexGeodesicSphere_coe, EuclideanSpace.inner_single_left,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    rw [hinner]
    have hz : (ec.symm (e u.1)) 0 =
        (u.1 (Fin.castAdd (2 * n) 0) : ℂ) + (u.1 (Fin.castAdd (2 * n) 1) : ℂ) * Complex.I := by
      rw [TauCeti.complexEuclideanRealLinearIsometryEquiv_symm_apply]
      have h0 : idxEquiv.symm (Fin.cast (Nat.mul_comm (n + 1) 2) (finProdFinEquiv ((0 : Fin (n +
        1)), (0 : Fin 2)))) = Fin.castAdd (2 * n) 0 := by ext; simp [idxEquiv, finProdFinEquiv]
      have h1 : idxEquiv.symm (Fin.cast (Nat.mul_comm (n + 1) 2)
          (finProdFinEquiv ((0 : Fin (n + 1)), (1 : Fin 2)))) = Fin.castAdd (2 * n) 1 := by
        ext; simp [idxEquiv, finProdFinEquiv, Nat.mod_eq_of_lt (show 1 < 2 * (n + 1) by omega)]
      simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, h0, h1]
    rw [hz]
    have hsq : ‖(u.1 (Fin.castAdd (2 * n) 0) : ℂ) +
        (u.1 (Fin.castAdd (2 * n) 1) : ℂ) * Complex.I‖ ^ 2 =
        ‖WithLp.toLp 2 (fun i : Fin 2 ↦ u.1 (Fin.castAdd (2 * n) i))‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_add_mul_I, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [hfun, integral_sphere_comp_norm_proj (g := g) (by omega) (by omega)
    (hf_meas.comp Real.continuous_arccos.measurable)]
  have hconst :
      2 * Real.Gamma (((2 + 2 * n : ℕ) : ℝ) / 2) /
          (Real.Gamma (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((2 * n : ℕ) : ℝ) / 2)) =
        2 * (n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show (((2 + 2 * n : ℕ) : ℝ) / 2) = (n : ℝ) + 1 by push_cast; ring,
      show (((2 : ℕ) : ℝ) / 2) = 1 by norm_num,
      show (((2 * n : ℕ) : ℝ) / 2) = (n : ℝ) by push_cast; ring,
      Real.Gamma_one, one_mul, Real.Gamma_add_one hn_pos.ne']
    have hgn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    field_simp [hgn]
  rw [hconst]; congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  simp only [g, show 2 - 1 = 1 from rfl, pow_one,
    Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])]

/-- **Zonal integral formula on `ℍℙ^n`** (`1 ≤ n`, `D = 4n`, `α = 2n - 1`, `β = 1`)
around any center `y : TauCeti.QuaternionicProjectiveSpace n`. -/
theorem integral_quaternionicDist_eq {n : ℕ} (hn : 1 ≤ n)
    (y : TauCeti.QuaternionicProjectiveSpace n) {f : ℝ → ℝ} (hf_meas : Measurable f) :
    ∫ x, f (quaternionicDist y x) ∂quaternionicProjectiveMeasure n =
      (4 * (n : ℝ) * (2 * (n : ℝ) + 1)) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          f θ * Real.sin θ ^ (4 * n - 1) * Real.cos θ ^ 3 := by
  obtain ⟨A, hy, _⟩ := quaternionic_exists_unitary_pair_eq
    (x₁ := quaternionicGeodesicPoint hn 0) (x₂ := quaternionicGeodesicPoint hn 0)
    (y₁ := y) (y₂ := y) (by simp)
  rw [integral_shift_of_mp (measurePreserving_quaternionicSMul A) hy (quaternionicDist_smul A _)
    (hf_meas.comp (continuous_quaternionicDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable,
    quaternionicProjectiveMeasure_def]
  let eq_ := quaternionicRealLinearIsometryEquiv (n + 1)
  have hmk_cont :
      Continuous (TauCeti.QuaternionicProjectiveSpace.mk n ∘ eq_.symm.unitSphereIsometryEquiv) :=
    (TauCeti.QuaternionicProjectiveSpace.continuous_mk n).comp
      eq_.symm.unitSphereIsometryEquiv.continuous
  have hcomp_meas : AEStronglyMeasurable
      (fun x ↦ f (quaternionicDist (quaternionicGeodesicPoint hn 0) x))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (4 * (n + 1))))).map
        (TauCeti.QuaternionicProjectiveSpace.mk n ∘ eq_.symm.unitSphereIsometryEquiv)) :=
    (hf_meas.comp (continuous_quaternionicDist.comp
      (continuous_const.prodMk continuous_id)).measurable).aestronglyMeasurable
  rw [integral_map hmk_cont.measurable.aemeasurable hcomp_meas]
  have hdim : 4 + 4 * n = 4 * (n + 1) := by omega
  rw [integral_uniformSphere_congrLeft hdim
    (φ := fun u ↦ f (quaternionicDist (quaternionicGeodesicPoint hn 0)
      ((TauCeti.QuaternionicProjectiveSpace.mk n ∘ eq_.symm.unitSphereIsometryEquiv) u)))
    (hf_meas.comp (continuous_quaternionicDist.comp (continuous_const.prodMk hmk_cont)).measurable)]
  let idxEquiv : Fin (4 + 4 * n) ≃ Fin (4 * (n + 1)) := finCongr hdim
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ idxEquiv
  let g : ℝ → ℝ := fun t ↦ f (Real.arccos t)
  have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin (4 + 4 * n))) 1 ↦
      f (quaternionicDist (quaternionicGeodesicPoint hn 0)
        ((TauCeti.QuaternionicProjectiveSpace.mk n ∘ eq_.symm.unitSphereIsometryEquiv)
          (sphereCongr hdim u)))) =
      fun u ↦ g ‖WithLp.toLp 2 (fun i : Fin 4 ↦ u.1 (Fin.castAdd (4 * n) i))‖ := by
    funext u; dsimp only [g, Function.comp_apply]
    rw [quaternionicGeodesicPoint_def, quaternionicDist_mk]; congr 2
    have hsum :
        ∑ i : Fin (n + 1), star ((quaternionicGeodesicSphere hn 0).1 i) *
          (eq_.symm.unitSphereIsometryEquiv (sphereCongr hdim u) :
            PiLp 2 fun _ : Fin (n + 1) ↦ ℍ) i = (eq_.symm (e u.1)) 0 := by
      rw [Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp [sphereCongr, e, idxEquiv, quaternionicGeodesicSphere_coe,
          LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
      · intro k _ hk0; simp [quaternionicGeodesicSphere_coe, hk0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hcoord : ∀ a : Fin 4,
        idxEquiv.symm (quatCoordEquiv (n + 1) (0, a)) = Fin.castAdd (4 * n) a := fun a ↦ by
      ext; simp [idxEquiv, quatCoordEquiv, finProdFinEquiv]
    change ‖Quaternion.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun a : Fin 4 ↦ (e u.1) (quatCoordEquiv (n + 1) (0, a)))‖ = _
    rw [Quaternion.linearIsometryEquivTuple.symm.norm_map]
    refine congrArg norm ?_
    ext a; simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, hcoord a]
  rw [hfun, integral_sphere_comp_norm_proj (g := g) (by omega) (by omega)
    (hf_meas.comp Real.continuous_arccos.measurable)]
  have hconst :
      2 * Real.Gamma (((4 + 4 * n : ℕ) : ℝ) / 2) /
          (Real.Gamma (((4 : ℕ) : ℝ) / 2) * Real.Gamma (((4 * n : ℕ) : ℝ) / 2)) =
        4 * (n : ℝ) * (2 * (n : ℝ) + 1) := by
    have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
    rw [show (((4 + 4 * n : ℕ) : ℝ) / 2) = (2 * (n : ℝ) + 1) + 1 by push_cast; ring,
      show (((4 : ℕ) : ℝ) / 2) = 2 by norm_num,
      show (((4 * n : ℕ) : ℝ) / 2) = 2 * (n : ℝ) by push_cast; ring,
      Real.Gamma_two, one_mul, Real.Gamma_add_one (by linarith), Real.Gamma_add_one hn_pos.ne']
    have hgn : Real.Gamma (2 * (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
    field_simp [hgn]; norm_num
  rw [hconst]; congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
  simp only [g, Real.arccos_cos hθ.1 (by linarith [Real.pi_pos, hθ.2])]

end ZonalIntegration

/-! ### 3. Concrete Sanity and Witness Theorems -/

section SanityChecks

/-- Concrete witness on `ℝℙ^1`: the orthogonal geodesic points at `θ = 0` and `θ = π / 2` have
geodesic Fubini–Study distance `π / 2`. -/
theorem realDist_orthogonal_rp1 :
    realDist (realGeodesicPoint (n := 1) le_rfl 0)
      (realGeodesicPoint (n := 1) le_rfl (Real.pi / 2)) = Real.pi / 2 :=
  realDist_geodesicPoint le_rfl ⟨(half_pos Real.pi_pos).le, le_rfl⟩

/-- Concrete ball-measure witness on `ℂℙ^1`: for any center `y` and radius `r ∈ [0, π / 2]`,
the closed geodesic ball `{x | TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x ≤ r}` has
normalized measure `Real.sin r ^ 2`. -/
theorem complexProjectiveMeasure_real_closedBall_cp1 (y : TauCeti.ComplexProjectiveSpace 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (Real.pi / 2)) :
    (complexProjectiveMeasure 1).real
        {x | TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x ≤ r} = Real.sin r ^ 2 := by
  let f : ℝ → ℝ := Set.indicator (Iic r) (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Iic
  have hball_meas : MeasurableSet
      {x : TauCeti.ComplexProjectiveSpace 1 |
        TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x ≤ r} :=
    (isClosed_le (TauCeti.ComplexProjectiveSpace.continuous_fubiniStudyDist.comp
      (continuous_const.prodMk continuous_id)) continuous_const).measurableSet
  have hind : (complexProjectiveMeasure 1).real
        {x | TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x ≤ r} =
      ∫ x, f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x)
        ∂complexProjectiveMeasure 1 := by
    have hfun : (fun x : TauCeti.ComplexProjectiveSpace 1 ↦
          f (TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x)) =
        Set.indicator {x | TauCeti.ComplexProjectiveSpace.fubiniStudyDist y x ≤ r}
          (fun _ ↦ (1 : ℝ)) := by
      ext x; simp [f, Set.indicator]
    rw [hfun, integral_indicator_const _ hball_meas, smul_eq_mul, mul_one]
  rw [hind, integral_complexDist_eq (n := 1) le_rfl y hf_meas]
  have h1 : IntervalIntegrable (fun θ ↦ f θ * Real.sin θ * Real.cos θ) volume 0 r :=
    (Continuous.intervalIntegrable (Real.continuous_sin.mul Real.continuous_cos) 0 r).congr
      (by
        rw [Set.uIoc_of_le hr.1]; intro θ hθ
        simp [f, Set.indicator_of_mem (Set.mem_Iic.mpr hθ.2)])
  have h2 : IntervalIntegrable (fun θ ↦ f θ * Real.sin θ * Real.cos θ) volume r (Real.pi / 2) :=
    (Continuous.intervalIntegrable (continuous_const (y := (0 : ℝ))) r (Real.pi / 2)).congr (by
      rw [Set.uIoc_of_le hr.2]; intro θ hθ
      simp [f, Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt hθ.1))])
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      f θ * Real.sin θ ^ (2 * 1 - 1) * Real.cos θ =
      ∫ θ in (0 : ℝ)..r, Real.sin θ * Real.cos θ := by
    simp only [Nat.mul_one, show 2 - 1 = 1 from rfl, pow_one]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hi1 : ∫ θ in (0 : ℝ)..r, f θ * Real.sin θ * Real.cos θ =
        ∫ θ in (0 : ℝ)..r, Real.sin θ * Real.cos θ :=
      intervalIntegral.integral_congr fun θ hθ ↦ by
        rw [Set.uIcc_of_le hr.1] at hθ
        simp [f, Set.indicator_of_mem (Set.mem_Iic.mpr hθ.2)]
    have hi2 : ∫ θ in r..(Real.pi / 2), f θ * Real.sin θ * Real.cos θ = 0 := by
      rw [intervalIntegral.integral_of_le hr.2]
      exact setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
        simp [f, Set.indicator_of_notMem (mt Set.mem_Iic.mp (not_le_of_gt hθ.1))]
    rw [hi1, hi2, add_zero]
  rw [hsplit]
  have hftc : ∫ θ in (0 : ℝ)..r, Real.sin θ * Real.cos θ = Real.sin r ^ 2 / 2 := by
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := fun θ _ ↦ by
      convert ((Real.hasDerivAt_sin θ).pow 2).div_const 2 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (Real.continuous_sin.mul Real.continuous_cos) 0 r)]
    simp
  rw [hftc]; push_cast; ring

end SanityChecks

end

end ProjectiveSpaceMetric
