module

public import PaperLib.Geometry.Contact.HopfLift
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Instances.Stiefel

import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Complex Quadrics as Kähler Submanifolds of `ℂP^{m+1}(4)`

Canonical complex Kähler manifold structure on the smooth complex quadric hypersurface
`Q^m = { [z] ∈ ℂP^{m+1} | ∑ i, z i ^ 2 = 0 }` embedded in complex projective space `ℂP^{m+1}(4)`
of constant holomorphic sectional curvature `4`:

1. **Quadric locus and carrier (`ComplexQuadric.quadricForm`, `ComplexQuadric.quadricSet`,
   `ComplexQuadric`)**: compact Hausdorff induced subspace of
   `TauCeti.ComplexProjectiveSpace (m + 1)` with unit-sphere quotient presentation `mk` and
   canonical `basePoint`.
2. **Complex analytic submanifold structure**: local flattening via the complemented-kernel
   implicit function theorem in standard affine charts, linear-slice charts on `quadricSet m`, and
   chart pullback along `equivQuadricSet`, yielding `ComplexQuadric.instChartedSpace`,
   `ComplexQuadric.instIsManifold`, `ComplexQuadric.instIsManifoldReal`,
   `ComplexQuadric.isSmoothEmbedding_toProj_complex`, `ComplexQuadric.isSmoothEmbedding_toProj`,
   and `ComplexQuadric.isPseudoholomorphic_toProj`.
3. **Induced `c = 4` Fubini–Study Kähler geometry**: pulled-back Kähler form `kahlerForm`,
   Riemannian bundle metric `riemannianMetric`, isometric embedding `isIsometricEmbedding_toProj`,
   and covariant constancy `∇^{Q^m} J = 0` (`isKahlerStructure_ofComplexManifold`).
4. **Symmetries**: unitary biholomorphic isometries
   `ComplexQuadric.unitaryIsometry` of `ℂPⁿ(4)` and orthogonal biholomorphic
   Riemannian isometries `ComplexQuadric.orthogonalIsometry` of `Q^m`.
5. **Topology**: path-connectedness and connectedness for `m ≥ 1` via a continuous surjection from
   the Stiefel manifold `TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2` (using a three-path
   sphere argument on orthogonal complements for `ComplexQuadric.pathConnectedSpace_stiefel_two`),
   contrasted with disconnectedness at `m = 0` (`ComplexQuadric.not_connectedSpace_zero`).

## Main declarations

- `ComplexQuadric.quadricForm`, `ComplexQuadric.quadricSet`, `ComplexQuadric`,
  `ComplexQuadric.mk`, `ComplexQuadric.basePoint`, `ComplexQuadric.equivQuadricSet`.
- `ComplexQuadric.instChartedSpace`, `ComplexQuadric.instIsManifold`,
  `ComplexQuadric.instIsManifoldReal`, `ComplexQuadric.isSmoothEmbedding_toProj_complex`,
  `ComplexQuadric.isSmoothEmbedding_toProj`, `ComplexQuadric.isPseudoholomorphic_toProj`.
- `ComplexQuadric.kahlerForm`, `ComplexQuadric.isKahler_kahlerForm`,
  `ComplexQuadric.riemannianMetric`, `ComplexQuadric.instRiemannianBundle`,
  `ComplexQuadric.instIsContMDiffRiemannianBundle`, `ComplexQuadric.isIsometricEmbedding_toProj`,
  `ComplexQuadric.isKahlerStructure_ofComplexManifold`.
- `ComplexQuadric.unitaryMap`, `ComplexQuadric.unitaryIsometry`,
  `ComplexQuadric.orthogonalToLinearIsometry`, `ComplexQuadric.orthogonalIsometry`.
- `ComplexQuadric.pathConnectedSpace_stiefel_two`, `ComplexQuadric.stiefelToQuadric`,
  `ComplexQuadric.pathConnectedSpace_of_one_le`, `ComplexQuadric.connectedSpace_of_one_le`,
  `ComplexQuadric.not_connectedSpace_zero`.
-/

public section

noncomputable section

open Bundle Function Manifold Metric Module Set TauCeti Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff InnerProductSpace Manifold Matrix TauCeti TauCeti.ComplexManifold Topology

/-! ### 1. Quadric Locus and Carrier `ComplexQuadric m` -/

/-- The smooth complex quadric `Q^m ⊂ ℂP^{m+1}` of complex dimension `m`, realized as the locus
`{ [z] ∈ ℂP^{m+1} | ∑ i, z i ^ 2 = 0 }`. -/
@[ext]
structure ComplexQuadric (m : ℕ) : Type where
  ofProj ::
  /-- Inclusion of a point of `Q^m` into `ℂP^{m+1}`. -/
  toProj : ComplexProjectiveSpace (m + 1)
  /-- Defining homogeneous quadratic relation `∑ i, z i ^ 2 = 0` on homogeneous coordinates. -/
  mem_quadric : toProj ∈ Set.ofPred (ComplexProjectiveSpace.lift (m + 1)
    (fun z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 ↦
      (∑ i : Fin (m + 2), (z : EuclideanSpace ℂ (Fin (m + 2))) i ^ 2) = 0)
    (fun c z ↦ by
      have hc : (c : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere c
      have hsmul :
          (∑ i : Fin (m + 2),
              ((c • z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :
                EuclideanSpace ℂ (Fin (m + 2))) i ^ 2) =
            (c : ℂ) ^ 2 * ∑ i : Fin (m + 2), (z : EuclideanSpace ℂ (Fin (m + 2))) i ^ 2 := by
        change (∑ i : Fin (m + 2),
            ((c : ℂ) • (z : EuclideanSpace ℂ (Fin (m + 2)))) i ^ 2) = _
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [hsmul, mul_eq_zero, pow_eq_zero_iff (by norm_num), or_iff_right hc]))

namespace ComplexQuadric

/-- The standard nondegenerate complex quadratic form `∑ i, v i ^ 2` on `ℂ^{m+2}`. -/
def quadricForm (m : ℕ) (v : EuclideanSpace ℂ (Fin (m + 2))) : ℂ :=
  ∑ i : Fin (m + 2), v i ^ 2

/-- Definitional unfolding of `ComplexQuadric.quadricForm`. -/
theorem quadricForm_def (m : ℕ) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    quadricForm m v = ∑ i : Fin (m + 2), v i ^ 2 := by rfl

/-- Evaluation of `ComplexQuadric.quadricForm` on a vector in `ℂ^{m+2}`. -/
@[simp, grind =]
theorem quadricForm_apply (m : ℕ) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    quadricForm m v = ∑ i : Fin (m + 2), v i ^ 2 := by rfl

/-- Homogeneity of degree `2` of `ComplexQuadric.quadricForm` under complex scalar multiplication.
-/
theorem quadricForm_smul (m : ℕ) (c : ℂ) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    quadricForm m (c • v) = c ^ 2 * quadricForm m v := by
  simp only [quadricForm_apply, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- `quadricForm m` vanishes on `c • z` iff it vanishes on `z` for `c ∈ S¹`. -/
theorem quadricForm_eq_zero_circle_smul (m : ℕ) (c : sphere (0 : ℂ) 1)
    (z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :
    (quadricForm m ((c • z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :
        EuclideanSpace ℂ (Fin (m + 2))) = 0) =
      (quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0) := by
  have hc : (c : ℂ) ≠ 0 := ne_zero_of_mem_unit_sphere c
  change (quadricForm m ((c : ℂ) • (z : EuclideanSpace ℂ (Fin (m + 2)))) = 0) = _
  rw [quadricForm_smul, mul_eq_zero, pow_eq_zero_iff (by norm_num), or_iff_right hc]

/-- The projective quadric locus `{ [z] ∈ ℂP^{m+1} | ∑ i, z i ^ 2 = 0 }`. -/
def quadricSet (m : ℕ) : Set (ComplexProjectiveSpace (m + 1)) :=
  Set.ofPred (ComplexProjectiveSpace.lift (m + 1) (fun z ↦ quadricForm m (z : _) = 0)
    (quadricForm_eq_zero_circle_smul m))

/-- Definitional unfolding of `ComplexQuadric.quadricSet`. -/
theorem quadricSet_def (m : ℕ) :
    quadricSet m = Set.ofPred (ComplexProjectiveSpace.lift (m + 1)
      (fun z ↦ quadricForm m (z : _) = 0) (quadricForm_eq_zero_circle_smul m)) := by rfl

/-- A point `[z] ∈ ℂP^{m+1}` belongs to `quadricSet m` iff `quadricForm m z = 0`. -/
@[simp, grind =]
theorem mk_mem_quadricSet_iff (m : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1) :
    ComplexProjectiveSpace.mk (m + 1) z ∈ quadricSet m ↔
      quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0 := by
  rw [quadricSet_def, Set.mem_ofPred_eq, ComplexProjectiveSpace.lift_mk]

/-- `quadricSet m` is closed in `ComplexProjectiveSpace (m + 1)`. -/
theorem isClosed_quadricSet (m : ℕ) : IsClosed (quadricSet m) := by
  rw [← (ComplexProjectiveSpace.isOpenQuotientMap_mk (m + 1)).isQuotientMap.isClosed_preimage]
  have hpre : ComplexProjectiveSpace.mk (m + 1) ⁻¹' quadricSet m =
      {z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 | quadricForm m (z : _) = 0} := by
    ext z; exact mk_mem_quadricSet_iff m z
  rw [hpre]
  have hcd : ContDiff ℝ ∞ (fun v : EuclideanSpace ℂ (Fin (m + 2)) ↦ quadricForm m v) := by
    simp only [quadricForm_apply]
    exact ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).contDiff.pow 2
  exact isClosed_eq (hcd.continuous.comp continuous_subtype_val) continuous_const

/-- `quadricSet m` is compact in `ComplexProjectiveSpace (m + 1)`. -/
theorem isCompact_quadricSet (m : ℕ) : IsCompact (quadricSet m) :=
  (isClosed_quadricSet m).isCompact

/-- Induced subspace topology on `ComplexQuadric m` from `ComplexProjectiveSpace (m + 1)`. -/
instance instTopologicalSpace (m : ℕ) : TopologicalSpace (ComplexQuadric m) :=
  TopologicalSpace.induced ComplexQuadric.toProj inferInstance

/-- `ComplexQuadric.toProj` is injective. -/
theorem toProj_injective (m : ℕ) :
    Function.Injective
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) :=
  fun _ _ h ↦ ComplexQuadric.ext h

/-- `ComplexQuadric.toProj` is a topological embedding. -/
theorem isEmbedding_toProj (m : ℕ) :
    IsEmbedding (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) :=
  ⟨⟨rfl⟩, toProj_injective m⟩

/-- `ComplexQuadric.toProj` is continuous. -/
@[fun_prop]
theorem continuous_toProj (m : ℕ) :
    Continuous (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) :=
  (isEmbedding_toProj m).continuous

/-- `ComplexQuadric m` is Hausdorff. -/
instance instT2Space (m : ℕ) : T2Space (ComplexQuadric m) :=
  (isEmbedding_toProj m).t2Space

/-- Homeomorphism between `ComplexQuadric m` and the subset `quadricSet m`. -/
def equivQuadricSet (m : ℕ) : ComplexQuadric m ≃ₜ quadricSet m where
  toFun p := ⟨p.toProj, p.mem_quadric⟩
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_toProj m)
  continuous_invFun := continuous_induced_rng.2 continuous_subtype_val

/-- Forward evaluation of `equivQuadricSet`. -/
@[simp, grind =]
theorem equivQuadricSet_apply (m : ℕ) (p : ComplexQuadric m) :
    (equivQuadricSet m p : ComplexProjectiveSpace (m + 1)) = p.toProj := by rfl

/-- Inverse evaluation of `equivQuadricSet`. -/
@[simp, grind =]
theorem toProj_equivQuadricSet_symm (m : ℕ) (q : quadricSet m) :
    ((equivQuadricSet m).symm q).toProj = q.1 := by rfl

/-- `ComplexQuadric m` is compact. -/
instance instCompactSpace (m : ℕ) : CompactSpace (ComplexQuadric m) :=
  have : CompactSpace (quadricSet m) := isCompact_iff_compactSpace.mp (isCompact_quadricSet m)
  (equivQuadricSet m).symm.compactSpace

/-- Quotient constructor sending a null unit vector in `S^{2m+3}` to a point of `Q^m`. -/
def mk (m : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
    (hz : quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0) : ComplexQuadric m :=
  ⟨ComplexProjectiveSpace.mk (m + 1) z, (mk_mem_quadricSet_iff m z).2 hz⟩

/-- Projective image of `ComplexQuadric.mk`. -/
@[simp, grind =]
theorem toProj_mk (m : ℕ) (z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
    (hz : quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0) :
    (mk m z hz).toProj = ComplexProjectiveSpace.mk (m + 1) z := by rfl

/-- Every point of `ComplexQuadric m` is represented by a null unit vector. -/
theorem mk_surjective (m : ℕ) (q : ComplexQuadric m) :
    ∃ (z : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1)
      (hz : quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0), mk m z hz = q := by
  obtain ⟨z, hz⟩ := ComplexProjectiveSpace.mk_surjective (m + 1) q.toProj
  have hq : quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0 :=
    (mk_mem_quadricSet_iff m z).1 (hz ▸ q.mem_quadric)
  exact ⟨z, hq, ComplexQuadric.ext hz⟩

/-- Two null unit vectors define the same point of `Q^m` iff they differ by a unit scalar. -/
theorem mk_eq_mk_iff (m : ℕ) {z w : sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1}
    (hz : quadricForm m (z : EuclideanSpace ℂ (Fin (m + 2))) = 0)
    (hw : quadricForm m (w : EuclideanSpace ℂ (Fin (m + 2))) = 0) :
    mk m z hz = mk m w hw ↔ ∃ c : sphere (0 : ℂ) 1, c • w = z := by
  rw [ComplexQuadric.ext_iff, toProj_mk, toProj_mk, ComplexProjectiveSpace.mk_eq_mk_iff]

private def baseVec (m : ℕ) : EuclideanSpace ℂ (Fin (m + 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℂ) +
    Complex.I • EuclideanSpace.single (1 : Fin (m + 2)) (1 : ℂ))

private theorem baseVec_apply_zero (m : ℕ) : baseVec m 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
  simp [baseVec]

private theorem baseVec_apply_one (m : ℕ) : baseVec m 1 = (Real.sqrt 2 : ℂ)⁻¹ * Complex.I := by
  simp [baseVec]

private theorem baseVec_apply_of_two_le (m : ℕ) {i : Fin (m + 2)} (hi : 2 ≤ i.1) :
    baseVec m i = 0 := by
  have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hi
  have hi1 : i ≠ 1 := fun h ↦ by simp [h] at hi
  simp [baseVec, hi0.symm, hi1.symm]

private theorem baseVec_mem_sphere (m : ℕ) :
    baseVec m ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 := by
  rw [mem_sphere_zero_iff_norm]
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ i : Fin m, ‖baseVec m i.succ.succ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [baseVec_apply_of_two_le m (by simp), norm_zero, sq_eq_zero_iff]
  simp only [Fin.succ_zero_eq_one, htail, add_zero]
  rw [baseVec_apply_zero, baseVec_apply_one, norm_mul, Complex.norm_I, mul_one, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private theorem quadricForm_baseVec (m : ℕ) : quadricForm m (baseVec m) = 0 := by
  rw [quadricForm_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have htail : ∑ i : Fin m, baseVec m i.succ.succ ^ 2 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [baseVec_apply_of_two_le m (by simp), sq_eq_zero_iff]
  simp only [Fin.succ_zero_eq_one, htail, add_zero]
  rw [baseVec_apply_zero, baseVec_apply_one, mul_pow, Complex.I_sq]
  ring

/-- Canonical basepoint `[(1/√2)(e₀ + i e₁)]` of `ComplexQuadric m` for every `m : ℕ`. -/
def basePoint (m : ℕ) : ComplexQuadric m :=
  mk m ⟨baseVec m, baseVec_mem_sphere m⟩ (quadricForm_baseVec m)

/-- `ComplexQuadric m` is nonempty for all `m : ℕ`. -/
instance instNonempty (m : ℕ) : Nonempty (ComplexQuadric m) :=
  ⟨basePoint m⟩

/-! ### 2. Complex Manifold Structure and Smooth Analytic Embedding `toProj` -/

private def quadricChartEq (m : ℕ) (w : Fin (m + 1) → ℂ) : ℂ :=
  1 + ∑ j : Fin (m + 1), w j ^ 2

private theorem contDiff_quadricChartEq (m : ℕ) : ContDiff ℂ ∞ (quadricChartEq m) := by
  change ContDiff ℂ ∞ (fun w : Fin (m + 1) → ℂ ↦ (1 : ℂ) + ∑ j : Fin (m + 1), w j ^ 2)
  exact contDiff_const.add (ContDiff.sum fun j _ ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j).contDiff.pow 2)

private theorem hasStrictFDerivAt_quadricChartEq (m : ℕ) (a : Fin (m + 1) → ℂ) :
    HasStrictFDerivAt (quadricChartEq m)
      (∑ j : Fin (m + 1), (2 * a j) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j) a := by
  have hterm (j : Fin (m + 1)) : HasStrictFDerivAt (fun w : Fin (m + 1) → ℂ ↦ w j ^ 2)
      ((2 * a j) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j) a := by
    have h := (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (m + 1) ↦ ℂ) j).hasStrictFDerivAt (x := a) |>.pow 2
    simpa [nsmul_eq_mul] using h
  rw [show quadricChartEq m = fun w ↦ (1 : ℂ) + ∑ j : Fin (m + 1), w j ^ 2 from rfl]
  simpa only [zero_add] using
    (hasStrictFDerivAt_const (1 : ℂ) a).fun_add (HasStrictFDerivAt.fun_sum fun j _ ↦ hterm j)

private theorem quadricChartEq_affineChart_eq_zero_iff {m : ℕ} (k : Fin (m + 2))
    {p : ComplexProjectiveSpace (m + 1)} (hp : p ∈ ComplexProjectiveSpace.affineOpen k) :
    p ∈ quadricSet m ↔ quadricChartEq m (ComplexProjectiveSpace.affineChart k p) = 0 := by
  obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective (m + 1) p
  have hzk : z.1 k ≠ 0 := (ComplexProjectiveSpace.mk_mem_affineOpen_iff k z).1 hp
  rw [mk_mem_quadricSet_iff, quadricForm_apply, quadricChartEq]
  have hsum : ∑ i : Fin (m + 2), z.1 i ^ 2 =
      z.1 k ^ 2 * (1 + ∑ j : Fin (m + 1), (ComplexProjectiveSpace.affineChart k
        (ComplexProjectiveSpace.mk (m + 1) z) j) ^ 2) := by
    have hinv := Fin.insertNth_self_removeNth k (fun i ↦ z.1 i ^ 2)
    rw [← hinv, Fin.sum_insertNth]
    simp only [Fin.removeNth_apply, ComplexProjectiveSpace.affineChart_apply,
      ComplexProjectiveSpace.ratio_mk, div_pow, ← Finset.sum_div, mul_add, mul_one]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hzk)]
  rw [hsum, mul_eq_zero, pow_eq_zero_iff (by norm_num), or_iff_right hzk]

private theorem quadricChartEq_deriv_range_eq_top {m : ℕ} {a : Fin (m + 1) → ℂ}
    (ha : quadricChartEq m a = 0) :
    (∑ j : Fin (m + 1), (2 * a j) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j).range = ⊤ := by
  have hne : a ≠ 0 := by
    intro h0
    simp [quadricChartEq, h0] at ha
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  rw [LinearMap.range_eq_top]
  intro c
  refine ⟨Pi.single j₀ (c / (2 * a j₀)), ?_⟩
  change (∑ j : Fin (m + 1), (2 * a j) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j)
      (Pi.single j₀ (c / (2 * a j₀))) = c
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact mul_div_cancel₀ c (mul_ne_zero two_ne_zero hj₀)

private theorem quadricChartEq_deriv_finrank_ker {m : ℕ} {a : Fin (m + 1) → ℂ}
    (ha : quadricChartEq m a = 0) :
    Module.finrank ℂ (∑ j : Fin (m + 1), (2 * a j) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j).ker = m := by
  have hnull := LinearMap.finrank_range_add_finrank_ker (∑ j : Fin (m + 1), (2 * a j) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j).toLinearMap
  have hr : (∑ j : Fin (m + 1), (2 * a j) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j).toLinearMap.range =
      ⊤ := quadricChartEq_deriv_range_eq_top ha
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hnull
  omega

private structure QuadricSliceChart (m : ℕ) (x : quadricSet m) where
  chart : OpenPartialHomeomorph (ComplexProjectiveSpace (m + 1)) ((Fin m → ℂ) × ℂ)
  mem_source : x.1 ∈ chart.source
  isSlice : TauCeti.IsSliceChart chart ((Set.univ : Set (Fin m → ℂ)) ×ˢ ({0} : Set ℂ))
    (quadricSet m)
  contMDiffOn_chart : ContMDiffOn 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ∞
    chart chart.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℂ, (Fin m → ℂ) × ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ∞
    chart.symm chart.target

private def quadricSliceChart (m : ℕ) (x : quadricSet m) : QuadricSliceChart m x := by
  let k := (ComplexProjectiveSpace.exists_mem_affineOpen x.1).choose
  have hk : x.1 ∈ ComplexProjectiveSpace.affineOpen k :=
    (ComplexProjectiveSpace.exists_mem_affineOpen x.1).choose_spec
  let a := ComplexProjectiveSpace.affineChart k x.1
  have ha : quadricChartEq m a = 0 := (quadricChartEq_affineChart_eq_zero_iff k hk).1 x.2
  let df := ∑ j : Fin (m + 1), (2 * a j) •
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (m + 1) ↦ ℂ) j
  have hker_comp : df.ker.ClosedComplemented :=
    ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range df
  have hslice := (hasStrictFDerivAt_quadricChartEq m a).exists_isSliceChart_preimage_zero
    (n := ∞) (quadricChartEq_deriv_range_eq_top ha) hker_comp isOpen_univ (mem_univ a)
    fun z _ ↦ (contDiff_quadricChartEq m).contDiffAt
  let e₀ := hslice.choose
  have he₀_src : a ∈ e₀.source := hslice.choose_spec.1
  have he₀_sm : ∀ z ∈ e₀.source, ContDiffAt ℂ ∞ e₀ z := hslice.choose_spec.2.2.1
  have he₀_symm : ∀ z ∈ e₀.target, ContDiffAt ℂ ∞ e₀.symm z := hslice.choose_spec.2.2.2.1
  have he₀_slice : TauCeti.IsSliceChart e₀ (df.ker : Set (Fin (m + 1) → ℂ))
      (quadricChartEq m ⁻¹' {0}) := hslice.choose_spec.2.2.2.2
  let N := df.ker.exists_isCompl.choose
  have hN : IsCompl df.ker N := df.ker.exists_isCompl.choose_spec
  have hKN : Submodule.IsTopCompl df.ker N :=
    Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hN
      df.ker.isClosed_of_finiteDimensional
  have hdim_N : Module.finrank ℂ N = 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hN
    rw [quadricChartEq_deriv_finrank_ker ha, Module.finrank_fin_fun] at hsum
    omega
  let eK : df.ker ≃L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq ((quadricChartEq_deriv_finrank_ker ha).trans
      (Module.finrank_fin_fun ℂ).symm)
  let eN : N ≃L[ℂ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (hdim_N.trans (Module.finrank_self ℂ).symm)
  let L : (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin m → ℂ) × ℂ :=
    (df.ker.prodEquivOfIsTopCompl N hKN).symm.trans (eK.prodCongr eN)
  let chart : OpenPartialHomeomorph (ComplexProjectiveSpace (m + 1)) ((Fin m → ℂ) × ℂ) :=
    (ComplexProjectiveSpace.affineChart k).trans (e₀.transHomeomorph L.toHomeomorph)
  have hmem_src : x.1 ∈ chart.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
      ComplexProjectiveSpace.affineChart_source]
    exact ⟨hk, he₀_src⟩
  have hL_mem : ∀ v : Fin (m + 1) → ℂ,
      L v ∈ (Set.univ : Set (Fin m → ℂ)) ×ˢ ({0} : Set ℂ) ↔ v ∈ df.ker := fun v ↦ by
    simp only [L, ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.prodCongr_apply,
      mem_prod, mem_univ, mem_singleton_iff, true_and, map_eq_zero_iff eN eN.injective]
    exact Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero df.ker N hKN.isCompl
  have hisSlice : TauCeti.IsSliceChart chart ((Set.univ : Set (Fin m → ℂ)) ×ˢ ({0} : Set ℂ))
      (quadricSet m) := by
    refine TauCeti.isSliceChart_iff.2 fun p hp ↦ ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
      ComplexProjectiveSpace.affineChart_source] at hp
    rw [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.transHomeomorph_apply,
      ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply, hL_mem,
      quadricChartEq_affineChart_eq_zero_iff k hp.1, ← Set.mem_singleton_iff, ← Set.mem_preimage,
      he₀_slice.mem_iff hp.2, SetLike.mem_coe]
  have hsm : ContMDiffOn 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, (Fin m → ℂ) × ℂ) ∞ chart chart.source := by
    intro p hp
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.transHomeomorph_source,
      ComplexProjectiveSpace.affineChart_source] at hp
    have haff : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ∞
        (ComplexProjectiveSpace.affineChart k) p :=
      (ComplexProjectiveSpace.contMDiffOn_affineChart k ∞).contMDiffAt
        ((ComplexProjectiveSpace.isOpen_affineOpen k).mem_nhds hp.1)
    have he : ContDiffAt ℂ ∞ (fun w ↦ L (e₀ w)) (ComplexProjectiveSpace.affineChart k p) :=
      L.contDiff.contDiffAt.comp _ (he₀_sm _ hp.2)
    exact (he.contMDiffAt.comp p haff).contMDiffWithinAt
  have hsymm : ContMDiffOn 𝓘(ℂ, (Fin m → ℂ) × ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ∞
      chart.symm chart.target := by
    intro z hz
    rw [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.transHomeomorph_target,
      ComplexProjectiveSpace.affineChart_target, preimage_univ, inter_univ] at hz
    have hzt : L.symm z ∈ e₀.target := hz
    have he : ContDiffAt ℂ ∞ (fun w ↦ e₀.symm (L.symm w)) z :=
      (he₀_symm _ hzt).comp z L.symm.contDiff.contDiffAt
    exact ((ComplexProjectiveSpace.contMDiff_affineChart_symm k ∞ _).comp z
      he.contMDiffAt).contMDiffWithinAt
  exact ⟨chart, hmem_src, hisSlice, hsm, hsymm⟩

private def quadricSetSliceChart (m : ℕ) (x : quadricSet m) :
    OpenPartialHomeomorph (ComplexProjectiveSpace (m + 1)) ((Fin m → ℂ) × ℂ) :=
  (quadricSliceChart m x).chart

/-- Charted-space atlas on the projective subset `quadricSet m` induced by ambient slice charts. -/
@[instance_reducible]
def quadricSetChartedSpace (m : ℕ) : ChartedSpace (Fin m → ℂ) (quadricSet m) :=
  TauCeti.linearSliceChartedSpace (quadricSetSliceChart m)
    (fun x ↦ (quadricSliceChart m x).isSlice)
    (fun x ↦ (quadricSliceChart m x).mem_source)

private theorem isManifold_quadricSet (m : ℕ) :
    let _ := quadricSetChartedSpace m
    IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ (quadricSet m) :=
  let _ := quadricSetChartedSpace m
  TauCeti.isManifold_linearSliceChartedSpace (quadricSetSliceChart m)
    (fun x ↦ (quadricSliceChart m x).isSlice)
    (fun x _ hz ↦ (quadricSliceChart m x).contMDiffOn_chart.contMDiffAt
      ((quadricSetSliceChart m x).open_source.mem_nhds hz))
    (fun x _ hz ↦ (quadricSliceChart m x).contMDiffOn_symm.contMDiffAt
      ((quadricSetSliceChart m x).open_target.mem_nhds hz))
    (fun x ↦ (quadricSliceChart m x).mem_source)

private theorem isSmoothEmbedding_subtypeVal_quadricSet (m : ℕ) :
    let _ := quadricSetChartedSpace m
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ∞
      (Subtype.val : quadricSet m → ComplexProjectiveSpace (m + 1)) := by
  let _ := quadricSetChartedSpace m
  let A : ((Fin m → ℂ) × ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])
  exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace (quadricSetSliceChart m)
    (fun x ↦ (quadricSliceChart m x).isSlice) (fun _ ↦ A)
    (fun x ↦ (quadricSliceChart m x).contMDiffOn_chart)
    (fun x ↦ (quadricSliceChart m x).contMDiffOn_symm)
    (fun x ↦ (quadricSliceChart m x).mem_source)

/-- Complex manifold atlas on `ComplexQuadric m` transferred from `quadricSet m`. -/
instance instChartedSpace (m : ℕ) : ChartedSpace (Fin m → ℂ) (ComplexQuadric m) :=
  let _ : ChartedSpace (Fin m → ℂ) (quadricSet m) := quadricSetChartedSpace m
  IsLocalHomeomorph.chartedSpaceComap (H := Fin m → ℂ) (equivQuadricSet m).isLocalHomeomorph

/-- `ComplexQuadric m` is a smooth complex manifold of complex dimension `m`. -/
instance instIsManifold (m : ℕ) : IsManifold 𝓘(ℂ, Fin m → ℂ) ∞ (ComplexQuadric m) := by
  let _ : ChartedSpace (Fin m → ℂ) (quadricSet m) := quadricSetChartedSpace m
  have := isManifold_quadricSet m
  exact IsLocalHomeomorph.isManifold_chartedSpaceComap (H := Fin m → ℂ)
    (equivQuadricSet m).isLocalHomeomorph

/-- `ComplexQuadric m` is a smooth real manifold modelled on `𝓘(ℝ, Fin m → ℂ)`. -/
instance instIsManifoldReal (m : ℕ) : IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ (ComplexQuadric m) :=
  (instIsManifold m).restrictScalars ℝ

private def equivQuadricSetDiffeomorph (m : ℕ) :
    let _ := quadricSetChartedSpace m
    ComplexQuadric m ≃ₘ^∞⟮𝓘(ℂ, Fin m → ℂ), 𝓘(ℂ, Fin m → ℂ)⟯ quadricSet m :=
  let _ : ChartedSpace (Fin m → ℂ) (quadricSet m) := quadricSetChartedSpace m
  { toEquiv := (equivQuadricSet m).toEquiv
    contMDiff_toFun := by
      exact IsLocalHomeomorph.contMDiff_chartedSpaceComap (H := Fin m → ℂ)
        (equivQuadricSet m).isLocalHomeomorph
    contMDiff_invFun := by
      have := isManifold_quadricSet m
      rw [IsLocalHomeomorph.contMDiff_chartedSpaceComap_iff (H := Fin m → ℂ)
        (equivQuadricSet m).isLocalHomeomorph]
      refine ⟨(equivQuadricSet m).symm.continuous, ?_⟩
      convert contMDiff_id (I := 𝓘(ℂ, Fin m → ℂ)) (n := ∞)
      ext q; simp }

/-- `ComplexQuadric.toProj` is a holomorphic `C^∞` smooth embedding into `ℂP^{m+1}`. -/
theorem isSmoothEmbedding_toProj_complex (m : ℕ) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin (m + 1) → ℂ) ∞
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) := by
  let _ : ChartedSpace (Fin m → ℂ) (quadricSet m) := quadricSetChartedSpace m
  have := isManifold_quadricSet m
  have hemb := TauCeti.isSmoothEmbedding_comp_diffeomorph (equivQuadricSetDiffeomorph m)
    (isSmoothEmbedding_subtypeVal_quadricSet m)
  have heq : (Subtype.val ∘ ⇑(equivQuadricSetDiffeomorph m)) = ComplexQuadric.toProj :=
    funext fun _ ↦ rfl
  rwa [heq] at hemb

/-- `ComplexQuadric.toProj` is a `C^∞` real smooth embedding into `ℂP^{m+1}`. -/
theorem isSmoothEmbedding_toProj (m : ℕ) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) := by
  have hc : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (isSmoothEmbedding_toProj_complex m).contMDiff.restrictScalars ℝ
  have : FiniteDimensional ℝ (Fin (m + 1) → ℂ) := FiniteDimensional.trans ℝ ℂ _
  refine ⟨ContMDiff.isImmersion_of_injective_mfderiv hc (by simp) fun x ↦ ?_,
    isEmbedding_toProj m⟩
  exact injective_mfderiv_restrictScalars ℝ
    ((isSmoothEmbedding_toProj_complex m).isImmersion.mfderiv_injective (by simp) x)

/-- `ComplexQuadric.toProj` is pseudoholomorphic for the canonical complex structures. -/
theorem isPseudoholomorphic_toProj (m : ℕ) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ)
        (ComplexQuadric m))
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin (m + 1) → ℂ)
        (ComplexProjectiveSpace (m + 1)))
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) :=
  isPseudoholomorphic_ofComplexManifold_iff.mpr
    ((isSmoothEmbedding_toProj_complex m).contMDiff.mdifferentiable (by simp))

/-! ### 3. Induced `c = 4` Fubini–Study Kähler Form, Riemannian Metric, and `∇ J = 0` -/

/-- Canonical induced Fubini–Study Kähler `2`-form on `ComplexQuadric m` from `ℂP^{m+1}(4)`. -/
def kahlerForm (m : ℕ) : SmoothTwoForm 𝓘(ℝ, Fin m → ℂ) (ComplexQuadric m) :=
  SmoothForm.mpullback ComplexQuadric.toProj (isSmoothEmbedding_toProj m).contMDiff
    (ComplexProjectiveSpace.fubiniStudyKahlerFormFour (m + 1))

/-- Definitional unfolding of `ComplexQuadric.kahlerForm`. -/
theorem kahlerForm_def (m : ℕ) :
    kahlerForm m = SmoothForm.mpullback ComplexQuadric.toProj (isSmoothEmbedding_toProj m).contMDiff
      (ComplexProjectiveSpace.fubiniStudyKahlerFormFour (m + 1)) := by rfl

/-- `kahlerForm m` is a Kähler form on `ComplexQuadric m`. -/
theorem isKahler_kahlerForm (m : ℕ) : (kahlerForm m).IsKahler (Fin m → ℂ) := by
  have hFS := ComplexProjectiveSpace.isKahler_fubiniStudyKahlerFormFour (m + 1)
  have hps := isPseudoholomorphic_toProj m
  rw [SmoothTwoForm.isKahler_iff]
  refine ⟨hFS.isClosed.mpullback _ _, ⟨SmoothTwoForm.invariant_iff.mpr fun p u v ↦ ?_,
    SmoothTwoForm.tames_iff.mpr fun p u hu ↦ ?_⟩⟩
  · have hcomm := (hps.isPseudoholomorphicAt p).mfderiv_apply_commute
    rw [kahlerForm_def, SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback, hcomm u, hcomm v]
    exact SmoothTwoForm.invariant_iff.mp hFS.invariant (toProj p) _ _
  · have hcomm := (hps.isPseudoholomorphicAt p).mfderiv_apply_commute u
    have hinj := (isSmoothEmbedding_toProj m).isImmersion.mfderiv_injective (by simp) p
    rw [kahlerForm_def, SmoothForm.eval₂_mpullback, hcomm]
    exact SmoothTwoForm.tames_iff.mp hFS.tames (toProj p) _
      fun h0 ↦ hu ((injective_iff_map_eq_zero _).mp hinj u h0)

/-- Smooth induced Kähler Riemannian metric on `ComplexQuadric m`. -/
def riemannianMetric (m : ℕ) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun p : ComplexQuadric m ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) p) :=
  (isKahler_kahlerForm m).toContMDiffRiemannianMetric

/-- Definitional unfolding of `ComplexQuadric.riemannianMetric`. -/
theorem riemannianMetric_def (m : ℕ) :
    riemannianMetric m = (isKahler_kahlerForm m).toContMDiffRiemannianMetric := by rfl

/-- Canonical `RiemannianBundle` instance on `ComplexQuadric m`. -/
instance instRiemannianBundle (m : ℕ) :
    RiemannianBundle (fun p : ComplexQuadric m ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) p) :=
  ⟨(riemannianMetric m).toRiemannianMetric⟩

/-- Smoothness instance for the Riemannian bundle metric on `ComplexQuadric m`. -/
instance instIsContMDiffRiemannianBundle (m : ℕ) :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin m → ℂ) ∞ (Fin m → ℂ)
      (fun p : ComplexQuadric m ↦ TangentSpace 𝓘(ℝ, Fin m → ℂ) p) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric m)

/-- Pointwise inner product formula on `ComplexQuadric m`: `⟪u, v⟫ = ω(u, J v)`. -/
theorem inner_tangentSpace_eq_eval₂ (m : ℕ) (p : ComplexQuadric m)
    (u v : TangentSpace 𝓘(ℝ, Fin m → ℂ) p) :
    inner ℝ u v = (kahlerForm m).eval₂ p u
      (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ) (ComplexQuadric m) p v) :=
  (isKahler_kahlerForm m).toContMDiffRiemannianMetric_inner p u v

/-- The differential of `ComplexQuadric.toProj` preserves Riemannian inner products. -/
theorem inner_mfderiv_toProj (m : ℕ) (p : ComplexQuadric m)
    (u v : TangentSpace 𝓘(ℝ, Fin m → ℂ) p) :
    inner ℝ
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ComplexQuadric.toProj p u)
        (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ComplexQuadric.toProj p v) =
      inner ℝ u v := by
  rw [ComplexProjectiveSpace.inner_tangentSpace_eq_eval₂, inner_tangentSpace_eq_eval₂,
    ← ((isPseudoholomorphic_toProj m).isPseudoholomorphicAt p).mfderiv_apply_commute v,
    kahlerForm_def, SmoothForm.eval₂_mpullback]

/-- `ComplexQuadric.toProj : Q^m → ℂP^{m+1}(4)` is a `C^∞` Riemannian isometric embedding. -/
theorem isIsometricEmbedding_toProj (m : ℕ) :
    PaperLib.Geometry.Riemannian.IsIsometricEmbedding 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
      (ComplexQuadric.toProj : ComplexQuadric m → ComplexProjectiveSpace (m + 1)) :=
  isIsometricEmbedding_iff.2 ⟨isSmoothEmbedding_toProj m, inner_mfderiv_toProj m⟩

/-- `ofComplexManifold` on `ComplexQuadric m` is Riemannian-Hermitian. -/
theorem isRiemannianHermitian_ofComplexManifold (m : ℕ) :
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ)
      (ComplexQuadric m)).IsRiemannianHermitian := fun p u v ↦ by
  rw [inner_tangentSpace_eq_eval₂, inner_tangentSpace_eq_eval₂]
  exact SmoothTwoForm.invariant_iff.mp (isKahler_kahlerForm m).invariant p u _

/-- `ofComplexManifold` on `ComplexQuadric m` is a Kähler structure (`∇^{Q^m} J = 0`). -/
theorem isKahlerStructure_ofComplexManifold (m : ℕ) :
    (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ)
      (ComplexQuadric m)).IsKahlerStructure := by
  have hHerm := isRiemannianHermitian_ofComplexManifold m
  rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
  have hfund : (SmoothAlmostComplexStructure.ofComplexManifold (Fin m → ℂ)
      (ComplexQuadric m)).fundamentalTwoForm = kahlerForm m := by
    refine SmoothBundleForm.ext_eval₂ fun p u v ↦ ?_
    rw [hHerm.fundamentalTwoForm_eval₂_eq, inner_tangentSpace_eq_eval₂]
    exact SmoothTwoForm.invariant_iff.mp (isKahler_kahlerForm m).invariant p u v
  rw [hfund]
  exact isKahler_kahlerForm m

end ComplexQuadric

/-! ### 4. Unitary Isometries of `ℂPⁿ(4)` and `O(m + 2)` Isometries of `Q^m` -/

namespace ComplexQuadric

section UnitaryIsometries

open TauCeti.ComplexProjectiveSpace

private theorem unitaryMap_smul_invariant (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (c : sphere (0 : ℂ) 1) (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    ComplexProjectiveSpace.mk n
        ⟨U (c • x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1).1, by
          rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ =
      ComplexProjectiveSpace.mk n
        ⟨U x.1, by rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ := by
  have hvec : (⟨U (c • x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1).1, by
        rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ :
      sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) =
      c • ⟨U x.1, by rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ := by
    ext1
    change U ((c : ℂ) • x.1) = (c : ℂ) • U x.1
    exact U.map_smul (c : ℂ) x.1
  rw [hvec, mk_smul]

/-- Induced holomorphic transformation of `ComplexProjectiveSpace n` from a unitary equivalence
`U : ℂ^{n+1} ≃ₗᵢ[ℂ] ℂ^{n+1}`. -/
def unitaryMap (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    ComplexProjectiveSpace n → ComplexProjectiveSpace n :=
  ComplexProjectiveSpace.lift n (fun x ↦ ComplexProjectiveSpace.mk n ⟨U x.1, by
    rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩)
    (unitaryMap_smul_invariant n U)

/-- Action of `unitaryMap` on unit-sphere representatives. -/
@[simp, grind =]
theorem unitaryMap_mk (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (x : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1) :
    unitaryMap n U (ComplexProjectiveSpace.mk n x) =
      ComplexProjectiveSpace.mk n
        ⟨U x.1, by rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ :=
  ComplexProjectiveSpace.lift_mk n _ (unitaryMap_smul_invariant n U) x

private theorem unitaryMap_refl (n : ℕ) (p : ComplexProjectiveSpace n) :
    unitaryMap n (LinearIsometryEquiv.refl ℂ _) p = p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h x => simp

private theorem unitaryMap_trans (n : ℕ)
    (U₁ U₂ : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1)))
    (p : ComplexProjectiveSpace n) :
    unitaryMap n U₂ (unitaryMap n U₁ p) = unitaryMap n (U₁.trans U₂) p := by
  induction p using ComplexProjectiveSpace.inductionOn with
  | h x => simp

@[fun_prop]
private theorem continuous_unitaryMap (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    Continuous (unitaryMap n U) := by
  rw [(isOpenQuotientMap_mk n).isQuotientMap.continuous_iff]
  have hcomp : unitaryMap n U ∘ ComplexProjectiveSpace.mk n =
      fun x ↦ ComplexProjectiveSpace.mk n ⟨U x.1, by
        rw [mem_sphere_zero_iff_norm, U.norm_map, norm_eq_of_mem_sphere]⟩ :=
    funext fun x ↦ unitaryMap_mk n U x
  rw [hcomp]
  exact (continuous_mk n).comp ((U.continuous.comp continuous_subtype_val).subtype_mk _)

/-- `unitaryMap n U` is `C^∞` holomorphic on `ComplexProjectiveSpace n`. -/
theorem contMDiff_unitaryMap_complex (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (unitaryMap n U) := fun p ↦ by
  obtain ⟨k, hk⟩ := exists_mem_affineOpen p
  obtain ⟨l, hl⟩ := exists_mem_affineOpen (unitaryMap n U p)
  let ins : (Fin n → ℂ) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun z ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℂ) k 1 z)
  have hins_ne (z : Fin n → ℂ) : ins z ≠ 0 := fun h0 ↦ by
    have hk0 := congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) ↦ v k) h0
    simp [ins] at hk0
  let s (z : Fin n → ℂ) : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 :=
    ⟨(‖ins z‖⁻¹ : ℝ) • ins z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hins_ne z))]⟩
  have hs_chart (z : Fin n → ℂ) :
      (affineChart k).symm z = ComplexProjectiveSpace.mk n (s z) := by
    have hmem : ComplexProjectiveSpace.mk n (s z) ∈ affineOpen k := by
      rw [mk_mem_affineOpen_iff]
      simp [s, ins, norm_ne_zero_iff.mpr (hins_ne z)]
    have hrat : affineChart k (ComplexProjectiveSpace.mk n (s z)) = z := by
      ext j
      rw [affineChart_apply, ratio_mk]
      change (((‖ins z‖⁻¹ : ℝ) : ℂ) * ins z (k.succAbove j)) /
          (((‖ins z‖⁻¹ : ℝ) : ℂ) * ins z k) = z j
      rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
        (norm_ne_zero_iff.mpr (hins_ne z))))]
      simp [ins]
    conv_lhs => rw [← hrat]
    exact (affineChart k).left_inv (by simpa using hmem)
  have hins : ContDiff ℂ ∞ ins :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (n + 1) ↦ ℂ)).symm.contDiff.comp <|
      contDiff_pi.mpr fun j ↦ by
        induction j using k.succAboveCases with
        | x => simpa using contDiff_const (c := (1 : ℂ))
        | p i => simpa using contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) i
  let g : (Fin n → ℂ) → (Fin n → ℂ) := fun z j ↦ U (ins z) (l.succAbove j) / U (ins z) l
  have hU_coord (i : Fin (n + 1)) : ContDiff ℂ ∞ (fun z : Fin n → ℂ ↦ U (ins z) i) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) i).comp
      U.toLinearIsometry.toContinuousLinearMap).contDiff.comp hins
  have hU_ne : U (ins (affineChart k p)) l ≠ 0 := by
    have hmem : unitaryMap n U ((affineChart k).symm (affineChart k p)) ∈ affineOpen l := by
      rwa [(affineChart k).left_inv (by simpa using hk)]
    rw [hs_chart, unitaryMap_mk, mk_mem_affineOpen_iff] at hmem
    have hUs : U (s (affineChart k p)).1 =
        (‖ins (affineChart k p)‖⁻¹ : ℝ) • U (ins (affineChart k p)) :=
      U.map_smul ((‖ins (affineChart k p)‖⁻¹ : ℝ) : ℂ) (ins (affineChart k p))
    change U (s (affineChart k p)).1 l ≠ 0 at hmem
    rw [hUs, PiLp.smul_apply, Complex.real_smul] at hmem
    exact right_ne_zero_of_mul hmem
  have hg : ContDiffAt ℂ ∞ g (affineChart k p) := contDiffAt_pi.mpr fun j ↦
    (hU_coord (l.succAbove j)).contDiffAt.div (hU_coord l).contDiffAt hU_ne
  have haff : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (affineChart k) p :=
    (contMDiffOn_affineChart k ∞).contMDiffAt ((isOpen_affineOpen k).mem_nhds hk)
  have hcomp_at : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
      ((affineChart l).symm ∘ g ∘ affineChart k) p :=
    (contMDiff_affineChart_symm l ∞ _).comp p (hg.contMDiffAt.comp p haff)
  refine hcomp_at.congr_of_eventuallyEq ?_
  filter_upwards [((isOpen_affineOpen k).inter
    ((isOpen_affineOpen l).preimage (continuous_unitaryMap n U))).mem_nhds ⟨hk, hl⟩] with q hq
  have hql : unitaryMap n U q ∈ affineOpen l := hq.2
  have hU_eq (j : Fin n) : ratio l (l.succAbove j) (unitaryMap n U q) = g (affineChart k q) j := by
    have hq_eq := (affineChart k).left_inv (by simpa using hq.1)
    conv_lhs => rw [← hq_eq, hs_chart, unitaryMap_mk, ratio_mk]
    have hUs : U (s (affineChart k q)).1 =
        (‖ins (affineChart k q)‖⁻¹ : ℝ) • U (ins (affineChart k q)) :=
      U.map_smul ((‖ins (affineChart k q)‖⁻¹ : ℝ) : ℂ) (ins (affineChart k q))
    change U (s (affineChart k q)).1 (l.succAbove j) / U (s (affineChart k q)).1 l = _
    rw [hUs, PiLp.smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.real_smul]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero
      (norm_ne_zero_iff.mpr (hins_ne (affineChart k q)))))
  calc unitaryMap n U q = (affineChart l).symm (affineChart l (unitaryMap n U q)) :=
      ((affineChart l).left_inv (by simpa using hql)).symm
    _ = ((affineChart l).symm ∘ g ∘ affineChart k) q := by
      congr 1; ext j; rw [affineChart_apply, hU_eq j]; rfl

/-- Every unitary transformation preserves `fubiniStudyKahlerFormFour n`. -/
theorem mpullback_unitaryMap_fubiniStudyKahlerFormFour (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    SmoothForm.mpullback (unitaryMap n U)
        (by simpa only [modelWithCornersSelf_restrictScalars] using
          (contMDiff_unitaryMap_complex n U).restrictScalars ℝ)
        (fubiniStudyKahlerFormFour n) = fubiniStudyKahlerFormFour n := by
  let Uℝ : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin (n + 1)) :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      norm_map' := U.norm_map }
  let R := Uℝ.unitSphereRiemannianIsometry (n := 2 * n + 1) (k := 2 * n + 1)
  have hU_real : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ (unitaryMap n U) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (contMDiff_unitaryMap_complex n U).restrictScalars ℝ
  have hR_contact : SmoothForm.mpullback R R.contMDiff (complexSphereContactForm n) =
      complexSphereContactForm n := by
    ext x v
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, SmoothForm.mpullback_apply]
    have hmf : (fun i ↦ mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) R x (![v 0] i)) =
        ![mfderiv (𝓡 (2 * n + 1)) (𝓡 (2 * n + 1)) R x (v 0)] := by
      ext i; fin_cases i; rfl
    rw [hmf, complexSphereContactForm_def, SymplecticForm.sphereContactForm_apply,
      SymplecticForm.sphereContactForm_apply, complexSphereLinearSymplecticForm_apply,
      complexSphereLinearSymplecticForm_apply]
    have hcoe : (R x : EuclideanSpace ℂ (Fin (n + 1))) = U x :=
      Uℝ.coe_unitSphereRiemannianIsometry_apply x
    have hdrv : mvfderiv (𝓡 (2 * n + 1))
        (Subtype.val : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          EuclideanSpace ℂ (Fin (n + 1))) (R x) (mfderiv _ _ R x (v 0)) =
        U (mvfderiv (𝓡 (2 * n + 1)) (Subtype.val : _ → _) x (v 0)) := by
      have haux : ∀ (f g : sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1 →
          sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1), f = g →
          mvfderiv (𝓡 (2 * n + 1)) Subtype.val (f x) (mfderiv _ _ f x (v 0)) =
          mvfderiv (𝓡 (2 * n + 1)) Subtype.val (g x) (mfderiv _ _ g x (v 0)) := by
        rintro f g rfl; rfl
      rw [haux R Uℝ.unitSphereEquiv Uℝ.coe_unitSphereRiemannianIsometry]
      exact Uℝ.mvfderiv_coe_sphere_unitSphereEquiv x (v 0)
    rw [hcoe, hdrv, ← U.map_smul Complex.I _]
    congr 1
    exact Uℝ.inner_map_map _ _
  have hcomm : unitaryMap n U ∘ ComplexProjectiveSpace.mk n =
      ComplexProjectiveSpace.mk n ∘ R := funext fun x ↦ by
    rw [Function.comp_apply, Function.comp_apply, unitaryMap_mk]
    congr 1; ext1
    exact (Uℝ.coe_unitSphereRiemannianIsometry_apply x).symm
  have hpull : SmoothForm.mpullback (ComplexProjectiveSpace.mk n) (contMDiff_mk n)
      (SmoothForm.mpullback (unitaryMap n U) hU_real (fubiniStudyKahlerFormFour n)) =
      SmoothForm.mpullback (ComplexProjectiveSpace.mk n) (contMDiff_mk n)
        (fubiniStudyKahlerFormFour n) := by
    rw [SmoothForm.mpullback_mpullback]
    have hcongr : SmoothForm.mpullback (unitaryMap n U ∘ ComplexProjectiveSpace.mk n)
        (hU_real.comp (contMDiff_mk n)) (fubiniStudyKahlerFormFour n) =
        SmoothForm.mpullback (ComplexProjectiveSpace.mk n ∘ R)
          ((contMDiff_mk n).comp R.contMDiff) (fubiniStudyKahlerFormFour n) := by
      ext x v; simp only [SmoothForm.coe_mpullback, hcomm]
    rw [hcongr,
      ← SmoothForm.mpullback_mpullback R (ComplexProjectiveSpace.mk n) R.contMDiff (contMDiff_mk n),
      mpullback_mk_fubiniStudyKahlerFormFour, ← SmoothForm.mextDerivₗ_mpullback, hR_contact]
  exact SmoothForm.mpullback_injective_of_surjective (contMDiff_mk n)
    (ComplexProjectiveSpace.mk_surjective n) (surjective_mfderiv_mk n) hpull

/-- Unitary `RiemannianIsometry` of `ℂPⁿ(4)` induced by a unitary equivalence of `ℂ^{n+1}`. -/
def unitaryIsometry (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    RiemannianIsometry 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (ComplexProjectiveSpace n) (ComplexProjectiveSpace n) :=
  let Φℂ : ComplexProjectiveSpace n ≃ₘ^∞⟮𝓘(ℂ, Fin n → ℂ), 𝓘(ℂ, Fin n → ℂ)⟯
      ComplexProjectiveSpace n :=
    { toFun := unitaryMap n U
      invFun := unitaryMap n U.symm
      left_inv := fun p ↦ by rw [unitaryMap_trans, LinearIsometryEquiv.self_trans_symm,
        unitaryMap_refl]
      right_inv := fun p ↦ by rw [unitaryMap_trans, LinearIsometryEquiv.symm_trans_self,
        unitaryMap_refl]
      contMDiff_toFun := contMDiff_unitaryMap_complex n U
      contMDiff_invFun := contMDiff_unitaryMap_complex n U.symm }
  let Φℝ : ComplexProjectiveSpace n ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n → ℂ)⟯
      ComplexProjectiveSpace n :=
    { toEquiv := Φℂ.toEquiv
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ ⇑Φℂ
        simpa only [modelWithCornersSelf_restrictScalars] using Φℂ.contMDiff.restrictScalars ℝ
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ ⇑Φℂ.symm
        simpa only [modelWithCornersSelf_restrictScalars] using
          Φℂ.symm.contMDiff.restrictScalars ℝ }
  { toDiffeomorph := Φℝ
    inner_mfderiv' := fun p u v ↦ by
      have hJ : IsPseudoholomorphic
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n))
          (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (ComplexProjectiveSpace n))
          Φℝ :=
        isPseudoholomorphic_ofComplexManifold_iff.mpr (Φℂ.mdifferentiable (by simp))
      have hcomm := (hJ.isPseudoholomorphicAt p).mfderiv_apply_commute v
      have hΦ_eq : ⇑Φℝ = unitaryMap n U := rfl
      rw [ComplexProjectiveSpace.inner_tangentSpace_eq_eval₂,
        ComplexProjectiveSpace.inner_tangentSpace_eq_eval₂, ← hcomm,
        ← SmoothForm.eval₂_mpullback Φℝ Φℝ.contMDiff]
      have hpull : SmoothForm.mpullback Φℝ Φℝ.contMDiff (fubiniStudyKahlerFormFour n) =
          fubiniStudyKahlerFormFour n := by
        simpa only [hΦ_eq] using mpullback_unitaryMap_fubiniStudyKahlerFormFour n U
      rw [hpull] }

/-- Evaluation of `ComplexQuadric.unitaryIsometry`. -/
@[simp, grind =]
theorem coe_unitaryIsometry (n : ℕ)
    (U : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (n + 1))) :
    ⇑(unitaryIsometry n U) = unitaryMap n U := by rfl

end UnitaryIsometries

/-- Complexification of a real orthogonal matrix `A ∈ O(m + 2)` to a complex linear isometry
equivalence of `ℂ^{m+2}`. -/
def orthogonalToLinearIsometry (m : ℕ) (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) :
    EuclideanSpace ℂ (Fin (m + 2)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 2)) :=
  have hU : _root_.Matrix.map (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
      Complex.ofRealHom ∈ _root_.Matrix.unitaryGroup (Fin (m + 2)) ℂ := by
    rw [_root_.Matrix.mem_unitaryGroup_iff]
    have hstar : star (_root_.Matrix.map (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
          Complex.ofRealHom) =
        _root_.Matrix.map (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)ᵀ
          Complex.ofRealHom := by
      ext i j; simp [_root_.Matrix.star_apply]
    rw [hstar, ← _root_.Matrix.map_mul, (_root_.Matrix.mem_orthogonalGroup_iff _ _).mp A.2,
      _root_.Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]
  _root_.Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨_, hU⟩

/-- Coordinate formula for `orthogonalToLinearIsometry`. -/
@[simp, grind =]
theorem orthogonalToLinearIsometry_apply (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ)
    (v : EuclideanSpace ℂ (Fin (m + 2))) (i : Fin (m + 2)) :
    orthogonalToLinearIsometry m A v i =
      ∑ j : Fin (m + 2), ((A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j : ℂ) * v j := by
  rw [orthogonalToLinearIsometry, _root_.Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  change (_root_.Matrix.map (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    Complex.ofRealHom *ᵥ v.ofLp) i = _
  simp [_root_.Matrix.mulVec, dotProduct]

/-- `orthogonalToLinearIsometry m A` preserves `quadricForm m`. -/
theorem quadricForm_orthogonalToLinearIsometry (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) (v : EuclideanSpace ℂ (Fin (m + 2))) :
    quadricForm m (orthogonalToLinearIsometry m A v) = quadricForm m v := by
  simp only [quadricForm_apply, orthogonalToLinearIsometry_apply, sq, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hrow (k : Fin (m + 2)) :
      ∑ i : Fin (m + 2), (((A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i k : ℂ) * v k) *
          (((A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j : ℂ) * v j) =
        ((∑ i : Fin (m + 2), (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i k *
            (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j : ℝ) : ℂ) *
          (v k * v j) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl fun k _ ↦ hrow k]
  have horth (k : Fin (m + 2)) :
      (∑ i : Fin (m + 2), (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i k *
          (A : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) i j) =
        if k = j then (1 : ℝ) else 0 := by
    have hkj : (A.1ᵀ * A.1) k j =
        (1 : _root_.Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) k j :=
      congrFun (congrFun ((_root_.Matrix.mem_orthogonalGroup_iff' (Fin (m + 2)) ℝ).mp A.2) k) j
    rw [_root_.Matrix.mul_apply, _root_.Matrix.one_apply] at hkj
    simp only [_root_.Matrix.transpose_apply] at hkj
    exact hkj
  rw [Finset.sum_congr rfl fun k _ ↦ by rw [horth k]]
  simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem unitaryMap_orthogonalToLinearIsometry_mem (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) {p : ComplexProjectiveSpace (m + 1)}
    (hp : p ∈ quadricSet m) :
    unitaryMap (m + 1) (orthogonalToLinearIsometry m A) p ∈ quadricSet m := by
  obtain ⟨z, rfl⟩ := ComplexProjectiveSpace.mk_surjective (m + 1) p
  rw [unitaryMap_mk, mk_mem_quadricSet_iff]
  change quadricForm m (orthogonalToLinearIsometry m A z.1) = 0
  rw [quadricForm_orthogonalToLinearIsometry]
  exact (mk_mem_quadricSet_iff m z).1 hp

private def orthogonalQuadricFun (m : ℕ) (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ)
    (p : ComplexQuadric m) : ComplexQuadric m :=
  ⟨unitaryMap (m + 1) (orthogonalToLinearIsometry m A) p.toProj,
    unitaryMap_orthogonalToLinearIsometry_mem m A p.mem_quadric⟩

private theorem orthogonalToLinearIsometry_mul (m : ℕ)
    (A B : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) :
    orthogonalToLinearIsometry m (A * B) =
      (orthogonalToLinearIsometry m B).trans (orthogonalToLinearIsometry m A) := by
  ext v i
  simp only [orthogonalToLinearIsometry_apply, LinearIsometryEquiv.trans_apply,
    Submonoid.coe_mul, _root_.Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private theorem orthogonalToLinearIsometry_one (m : ℕ) :
    orthogonalToLinearIsometry m 1 = LinearIsometryEquiv.refl ℂ _ := by
  ext v i
  simp only [orthogonalToLinearIsometry_apply, OneMemClass.coe_one, _root_.Matrix.one_apply,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, LinearIsometryEquiv.coe_refl, id_eq]

private theorem orthogonalQuadricFun_inv (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) (p : ComplexQuadric m) :
    orthogonalQuadricFun m A⁻¹ (orthogonalQuadricFun m A p) = p := by
  apply ComplexQuadric.ext
  change unitaryMap (m + 1) (orthogonalToLinearIsometry m A⁻¹)
    (unitaryMap (m + 1) (orthogonalToLinearIsometry m A) p.toProj) =
    p.toProj
  rw [unitaryMap_trans, ← orthogonalToLinearIsometry_mul, inv_mul_cancel,
    orthogonalToLinearIsometry_one, unitaryMap_refl]

private theorem contMDiff_orthogonalQuadricFun_complex (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ∞ (orthogonalQuadricFun m A) := by
  rw [(isSmoothEmbedding_toProj_complex m).contMDiff_iff_comp]
  exact (contMDiff_unitaryMap_complex (m + 1)
    (orthogonalToLinearIsometry m A)).comp (isSmoothEmbedding_toProj_complex m).contMDiff

/-- Induced biholomorphic `RiemannianIsometry` of `ComplexQuadric m` from `A ∈ O(m + 2)`. -/
def orthogonalIsometry (m : ℕ) (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) :
    RiemannianIsometry 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) (ComplexQuadric m) (ComplexQuadric m) :=
  let Φℂ : ComplexQuadric m ≃ₘ^∞⟮𝓘(ℂ, Fin m → ℂ), 𝓘(ℂ, Fin m → ℂ)⟯ ComplexQuadric m :=
    { toFun := orthogonalQuadricFun m A
      invFun := orthogonalQuadricFun m A⁻¹
      left_inv := orthogonalQuadricFun_inv m A
      right_inv := fun p ↦ by simpa using orthogonalQuadricFun_inv m A⁻¹ p
      contMDiff_toFun := contMDiff_orthogonalQuadricFun_complex m A
      contMDiff_invFun := contMDiff_orthogonalQuadricFun_complex m A⁻¹ }
  let Φℝ : ComplexQuadric m ≃ₘ^∞⟮𝓘(ℝ, Fin m → ℂ), 𝓘(ℝ, Fin m → ℂ)⟯ ComplexQuadric m :=
    { toEquiv := Φℂ.toEquiv
      contMDiff_toFun := by
        change ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ ⇑Φℂ
        simpa only [modelWithCornersSelf_restrictScalars] using Φℂ.contMDiff.restrictScalars ℝ
      contMDiff_invFun := by
        change ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ ⇑Φℂ.symm
        simpa only [modelWithCornersSelf_restrictScalars] using
          Φℂ.symm.contMDiff.restrictScalars ℝ }
  { toDiffeomorph := Φℝ
    inner_mfderiv' := fun p u v ↦ by
      let U := unitaryIsometry (m + 1) (orthogonalToLinearIsometry m A)
      have hcomm : ComplexQuadric.toProj ∘ ⇑Φℝ = ⇑U ∘ ComplexQuadric.toProj := funext fun q ↦ rfl
      have hΦd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin m → ℂ) Φℝ p :=
        Φℝ.mdifferentiable (by simp) p
      have hpd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
          ComplexQuadric.toProj p :=
        (isSmoothEmbedding_toProj m).contMDiff.mdifferentiableAt (by simp)
      have hqd : MDifferentiableAt 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
          ComplexQuadric.toProj (Φℝ p) :=
        (isSmoothEmbedding_toProj m).contMDiff.mdifferentiableAt (by simp)
      have hUd : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) U (toProj p) :=
        U.mdifferentiableAt (toProj p)
      have hLHS := mfderiv_comp_apply p hqd hΦd
      have hRHS := mfderiv_comp_apply p hUd hpd
      have hcast : ∀ (f g : ComplexQuadric m → ComplexProjectiveSpace (m + 1)), f = g →
          ∀ w : TangentSpace 𝓘(ℝ, Fin m → ℂ) p,
          mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) f p w =
            tangentSpaceCast 𝓘(ℝ, Fin (m + 1) → ℂ) (g p) (f p)
              (mfderiv 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ) g p w) := by
        rintro f g rfl w; simp [tangentSpaceCast]
      have hcast_inner : ∀ (a b : ComplexProjectiveSpace (m + 1)) (hab : a = b)
          (x y : TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) a),
          inner ℝ (tangentSpaceCast 𝓘(ℝ, Fin (m + 1) → ℂ) a b x)
            (tangentSpaceCast 𝓘(ℝ, Fin (m + 1) → ℂ) a b y) = inner ℝ x y := by
        rintro a b rfl x y; simp [tangentSpaceCast]
      rw [← inner_mfderiv_toProj m (Φℝ p), ← hLHS u, ← hLHS v, hcast _ _ hcomm u, hcast _ _ hcomm v,
        hcast_inner _ _ (congrFun hcomm p).symm, hRHS u, hRHS v, U.inner_mfderiv,
        inner_mfderiv_toProj] }

/-- `ComplexQuadric.orthogonalIsometry m A` is `C^∞` holomorphic on `ComplexQuadric m`. -/
theorem contMDiff_orthogonalIsometry_complex (m : ℕ)
    (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ) :
    ContMDiff 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, Fin m → ℂ) ∞ (orthogonalIsometry m A) :=
  contMDiff_orthogonalQuadricFun_complex m A

/-- Equivariance of `ComplexQuadric.toProj` under `orthogonalIsometry` and `unitaryMap`. -/
@[simp, grind =]
theorem toProj_orthogonalIsometry (m : ℕ) (A : _root_.Matrix.orthogonalGroup (Fin (m + 2)) ℝ)
    (p : ComplexQuadric m) :
    (orthogonalIsometry m A p).toProj =
      unitaryMap (m + 1) (orthogonalToLinearIsometry m A) p.toProj := by
  rfl

/-! ### 5. Path-Connectedness (`1 ≤ m`) via `TauCeti.stiefel` and `m = 0` Disconnectedness -/

private theorem pathConnectedSpace_sphere_orth_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (w : E) :
    PathConnectedSpace (sphere (0 : (ℝ ∙ w)ᗮ) 1) := by
  have hdim : 2 ≤ Module.finrank ℝ (ℝ ∙ w)ᗮ := by
    have hadd := (ℝ ∙ w).finrank_add_finrank_orthogonal
    have h1 : Module.finrank ℝ (ℝ ∙ w) ≤ 1 := finrank_span_le_card ({w} : Set E)
    omega
  have hrank : 1 < Module.rank ℝ (ℝ ∙ w)ᗮ := by
    rw [← Module.finrank_eq_rank]
    exact Nat.one_lt_cast.2 (by omega)
  exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)

private theorem stiefel_two_joined_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (u v₁ v₂ : E)
    (h1 : ![u, v₁] ∈ stiefel E 2) (h2 : ![u, v₂] ∈ stiefel E 2) :
    Joined (⟨![u, v₁], h1⟩ : stiefel E 2) ⟨![u, v₂], h2⟩ := by
  obtain ⟨hu, hv₁, huv₁⟩ := mem_stiefel_two_iff.1 h1
  obtain ⟨_, hv₂, huv₂⟩ := mem_stiefel_two_iff.1 h2
  dsimp at hu hv₁ hv₂ huv₁ huv₂
  have hv₁_mem : v₁ ∈ (ℝ ∙ u)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rwa [real_inner_comm])
  have hv₂_mem : v₂ ∈ (ℝ ∙ u)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.2 (by rwa [real_inner_comm])
  let x₁ : sphere (0 : (ℝ ∙ u)ᗮ) 1 := ⟨⟨v₁, hv₁_mem⟩, by simpa [mem_sphere_zero_iff_norm] using hv₁⟩
  let x₂ : sphere (0 : (ℝ ∙ u)ᗮ) 1 := ⟨⟨v₂, hv₂_mem⟩, by simpa [mem_sphere_zero_iff_norm] using hv₂⟩
  obtain ⟨γ⟩ := (pathConnectedSpace_sphere_orth_singleton hE u).joined x₁ x₂
  refine ⟨{ toFun := fun t ↦ ⟨![u, ((γ t : (ℝ ∙ u)ᗮ) : E)], mem_stiefel_two_iff.2 ?_⟩
            continuous_toFun := ?_, source' := ?_, target' := ?_ }⟩
  · refine ⟨hu, ?_, ?_⟩
    · exact norm_eq_of_mem_sphere (γ t)
    · dsimp; rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (γ t : (ℝ ∙ u)ᗮ).2
  · refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)
  · ext i; fin_cases i <;> simp [x₁]
  · ext i; fin_cases i <;> simp [x₂]

private theorem stiefel_two_joined_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 3 ≤ Module.finrank ℝ E) (u₁ u₂ v : E)
    (h1 : ![u₁, v] ∈ stiefel E 2) (h2 : ![u₂, v] ∈ stiefel E 2) :
    Joined (⟨![u₁, v], h1⟩ : stiefel E 2) ⟨![u₂, v], h2⟩ := by
  obtain ⟨hu₁, hv, huv₁⟩ := mem_stiefel_two_iff.1 h1
  obtain ⟨hu₂, _, huv₂⟩ := mem_stiefel_two_iff.1 h2
  dsimp at hu₁ hu₂ hv huv₁ huv₂
  have hu₁_mem : u₁ ∈ (ℝ ∙ v)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rwa [real_inner_comm])
  have hu₂_mem : u₂ ∈ (ℝ ∙ v)ᗮ :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.2 (by rwa [real_inner_comm])
  let x₁ : sphere (0 : (ℝ ∙ v)ᗮ) 1 := ⟨⟨u₁, hu₁_mem⟩, by simpa [mem_sphere_zero_iff_norm] using hu₁⟩
  let x₂ : sphere (0 : (ℝ ∙ v)ᗮ) 1 := ⟨⟨u₂, hu₂_mem⟩, by simpa [mem_sphere_zero_iff_norm] using hu₂⟩
  obtain ⟨γ⟩ := (pathConnectedSpace_sphere_orth_singleton hE v).joined x₁ x₂
  refine ⟨{ toFun := fun t ↦ ⟨![((γ t : (ℝ ∙ v)ᗮ) : E), v], mem_stiefel_two_iff.2 ?_⟩
            continuous_toFun := ?_, source' := ?_, target' := ?_ }⟩
  · refine ⟨?_, hv, ?_⟩
    · exact norm_eq_of_mem_sphere (γ t)
    · dsimp; rw [real_inner_comm]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (γ t : (ℝ ∙ v)ᗮ).2
  · refine continuous_induced_rng.2 (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact continuous_subtype_val.comp (continuous_subtype_val.comp γ.continuous)
    · exact continuous_const
  · ext i; fin_cases i <;> simp [x₁]
  · ext i; fin_cases i <;> simp [x₂]

/-- The Stiefel manifold `TauCeti.stiefel E 2` of orthonormal `2`-frames in a real inner product
space of dimension `≥ 3` is path-connected. -/
theorem pathConnectedSpace_stiefel_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hE : 3 ≤ Module.finrank ℝ E) : PathConnectedSpace (stiefel E 2) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hne : Nonempty (stiefel E 2) := Set.nonempty_coe_sort.2 (nonempty_stiefel.2 (by omega))
  refine (pathConnectedSpace_iff _).2 ⟨hne, fun w₁ w₂ ↦ ?_⟩
  have hw₁ : w₁ = ⟨![w₁.1 0, w₁.1 1], by
      convert w₁.2; ext i; fin_cases i <;> rfl⟩ := Subtype.ext (by ext i; fin_cases i <;> rfl)
  have hw₂ : w₂ = ⟨![w₂.1 0, w₂.1 1], by
      convert w₂.2; ext i; fin_cases i <;> rfl⟩ := Subtype.ext (by ext i; fin_cases i <;> rfl)
  let K : Submodule ℝ E := (ℝ ∙ w₁.1 0) ⊔ (ℝ ∙ w₂.1 0)
  have hK : Module.finrank ℝ K ≤ 2 := by
    have hle : Module.finrank ℝ K ≤
        Module.finrank ℝ (ℝ ∙ w₁.1 0) + Module.finrank ℝ (ℝ ∙ w₂.1 0) :=
      Submodule.finrank_add_le_finrank_add_finrank (ℝ ∙ w₁.1 0) (ℝ ∙ w₂.1 0)
    have h1 : Module.finrank ℝ (ℝ ∙ w₁.1 0) ≤ 1 := finrank_span_le_card ({w₁.1 0} : Set E)
    have h2 : Module.finrank ℝ (ℝ ∙ w₂.1 0) ≤ 1 := finrank_span_le_card ({w₂.1 0} : Set E)
    omega
  have hKorth_pos : 0 < Module.finrank ℝ Kᗮ := by
    have hadd := K.finrank_add_finrank_orthogonal
    omega
  have : Nontrivial Kᗮ := Module.nontrivial_of_finrank_pos hKorth_pos
  obtain ⟨z₀, hz₀⟩ := exists_ne (0 : Kᗮ)
  let z : E := ‖(z₀ : E)‖⁻¹ • (z₀ : E)
  have hz₀_ne : (z₀ : E) ≠ 0 := fun h ↦ hz₀ (Subtype.ext h)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz₀_ne)]
  have hz_mem : z ∈ Kᗮ := Kᗮ.smul_mem _ z₀.2
  have hz_u₁ : inner ℝ (w₁.1 0) z = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1
      (Submodule.orthogonal_le le_sup_left hz_mem)
  have hz_u₂ : inner ℝ (w₂.1 0) z = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.1
      (Submodule.orthogonal_le le_sup_right hz_mem)
  have hu₁ : ‖w₁.1 0‖ = 1 := norm_eq_one_of_mem_stiefel w₁.2 0
  have hu₂ : ‖w₂.1 0‖ = 1 := norm_eq_one_of_mem_stiefel w₂.2 0
  have hm₁ : ![w₁.1 0, z] ∈ stiefel E 2 := mem_stiefel_two_iff.2 ⟨hu₁, hz_norm, hz_u₁⟩
  have hm₂ : ![w₂.1 0, z] ∈ stiefel E 2 := mem_stiefel_two_iff.2 ⟨hu₂, hz_norm, hz_u₂⟩
  have hp₁ := stiefel_two_joined_fst hE (w₁.1 0) (w₁.1 1) z
    (by convert w₁.2; ext i; fin_cases i <;> rfl) hm₁
  have hp₂ := stiefel_two_joined_snd hE (w₁.1 0) (w₂.1 0) z hm₁ hm₂
  have hp₃ := stiefel_two_joined_fst hE (w₂.1 0) z (w₂.1 1) hm₂
    (by convert w₂.2; ext i; fin_cases i <;> rfl)
  rw [hw₁, hw₂]
  exact (hp₁.trans hp₂).trans hp₃

private def ofRealVec (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 2))) :
    EuclideanSpace ℂ (Fin (m + 2)) :=
  WithLp.toLp 2 fun i ↦ (x i : ℂ)

/-- Null unit complex vector `(1/√2)(w₀ + i w₁)` associated to a real orthonormal `2`-frame. -/
def stiefelVec (m : ℕ) (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) :
    EuclideanSpace ℂ (Fin (m + 2)) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ofRealVec m (w.1 0) + Complex.I • ofRealVec m (w.1 1))

/-- Coordinate formula for `stiefelVec`. -/
@[simp, grind =]
theorem stiefelVec_apply (m : ℕ)
    (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) (i : Fin (m + 2)) :
    stiefelVec m w i =
      (Real.sqrt 2 : ℂ)⁻¹ * ((w.1 0 i : ℂ) + Complex.I * (w.1 1 i : ℂ)) := by rfl

/-- `stiefelVec m w` lies on the unit sphere `S^{2m+3} ⊂ ℂ^{m+2}`. -/
theorem stiefelVec_mem_sphere (m : ℕ)
    (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) :
    stiefelVec m w ∈ sphere (0 : EuclideanSpace ℂ (Fin (m + 2))) 1 := by
  obtain ⟨hu, hv, _⟩ := mem_stiefel_two_iff.1 w.2
  rw [mem_sphere_zero_iff_norm]
  refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hterm (i : Fin (m + 2)) :
      ‖stiefelVec m w i‖ ^ 2 = (2 : ℝ)⁻¹ * (w.1 0 i ^ 2 + w.1 1 i ^ 2) := by
    rw [stiefelVec_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow, Real.sq_sqrt (by norm_num),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, sq]
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h0 : ∑ i : Fin (m + 2), w.1 0 i ^ 2 = 1 := by
    have hsq : ‖w.1 0‖ ^ 2 = 1 := by rw [hu, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  have h1 : ∑ i : Fin (m + 2), w.1 1 i ^ 2 = 1 := by
    have hsq : ‖w.1 1‖ ^ 2 = 1 := by rw [hv, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  rw [h0, h1]
  norm_num

private theorem quadricForm_stiefelVec (m : ℕ)
    (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) :
    quadricForm m (stiefelVec m w) = 0 := by
  obtain ⟨hu, hv, huv⟩ := mem_stiefel_two_iff.1 w.2
  rw [quadricForm_apply]
  have hterm (i : Fin (m + 2)) :
      stiefelVec m w i ^ 2 = ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 *
        (((w.1 0 i ^ 2 - w.1 1 i ^ 2 : ℝ) : ℂ) +
          (2 * (w.1 0 i * w.1 1 i) : ℝ) * Complex.I) := by
    rw [stiefelVec_apply, mul_pow]
    congr 1
    push_cast
    linear_combination Complex.I_sq * (w.1 1 i : ℂ) ^ 2
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h0 : ∑ i : Fin (m + 2), w.1 0 i ^ 2 = 1 := by
    have hsq : ‖w.1 0‖ ^ 2 = 1 := by rw [hu, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  have h1 : ∑ i : Fin (m + 2), w.1 1 i ^ 2 = 1 := by
    have hsq : ‖w.1 1‖ ^ 2 = 1 := by rw [hv, one_pow]
    simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hsq
  have h01 : ∑ i : Fin (m + 2), w.1 0 i * w.1 1 i = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using huv
  have hdiff : ∑ i : Fin (m + 2), ((w.1 0 i ^ 2 - w.1 1 i ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, h0, h1, sub_self, Complex.ofReal_zero]
  have hcross : ∑ i : Fin (m + 2), ((2 * (w.1 0 i * w.1 1 i) : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, h01, mul_zero, Complex.ofReal_zero]
  rw [hdiff, hcross, zero_mul, add_zero, mul_zero]

/-- Continuous surjection `TauCeti.stiefel ℝ^{m+2} 2 → Q^m` sending an orthonormal `2`-frame
`(u, v)` to `[(1/√2)(u + i v)]`. -/
def stiefelToQuadric (m : ℕ) (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) :
    ComplexQuadric m :=
  mk m ⟨stiefelVec m w, stiefelVec_mem_sphere m w⟩ (quadricForm_stiefelVec m w)

/-- Projective image of `stiefelToQuadric`. -/
@[simp, grind =]
theorem toProj_stiefelToQuadric (m : ℕ)
    (w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2) :
    (stiefelToQuadric m w).toProj =
      ComplexProjectiveSpace.mk (m + 1) ⟨stiefelVec m w, stiefelVec_mem_sphere m w⟩ := by rfl

/-- `stiefelToQuadric m` is continuous. -/
@[fun_prop]
theorem continuous_stiefelToQuadric (m : ℕ) : Continuous (stiefelToQuadric m) := by
  rw [(isEmbedding_toProj m).continuous_iff]
  have hcomp : ComplexQuadric.toProj ∘ stiefelToQuadric m =
      fun w ↦ ComplexProjectiveSpace.mk (m + 1) ⟨stiefelVec m w, stiefelVec_mem_sphere m w⟩ :=
    funext fun w ↦ toProj_stiefelToQuadric m w
  rw [hcomp]
  have hofReal : Continuous (ofRealVec m) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (m + 2) ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun i ↦ Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ : Fin (m + 2) ↦ ℝ) i))
  have hw0 : Continuous (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2 ↦ w.1 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hw1 : Continuous (fun w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2 ↦ w.1 1) :=
    (continuous_apply 1).comp continuous_subtype_val
  have hvec : Continuous (stiefelVec m) :=
    ((hofReal.comp hw0).add ((hofReal.comp hw1).const_smul Complex.I)).const_smul
      ((Real.sqrt 2 : ℂ)⁻¹)
  exact (ComplexProjectiveSpace.continuous_mk (m + 1)).comp (hvec.subtype_mk _)

/-- `stiefelToQuadric m` is surjective for every `m : ℕ`. -/
theorem surjective_stiefelToQuadric (m : ℕ) : Function.Surjective (stiefelToQuadric m) := by
  intro q
  obtain ⟨z, hz, rfl⟩ := mk_surjective m q
  let x : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun i ↦ (z.1 i).re
  let y : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun i ↦ (z.1 i).im
  have hsum : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    have h1 : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 z.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    change ‖(z.1 i).re‖ ^ 2 + ‖(z.1 i).im‖ ^ 2 = ‖z.1 i‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, sq, sq]
  have hquad_re : ‖x‖ ^ 2 - ‖y‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hz
    rw [quadricForm_apply, Complex.re_sum, Complex.zero_re] at hre
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hre
    simp [x, y, Real.norm_eq_abs, sq, Complex.mul_re]
  have hquad_im : inner ℝ x y = 0 := by
    have him := congrArg Complex.im hz
    rw [quadricForm_apply, Complex.im_sum, Complex.zero_im] at him
    have him' : 2 * inner ℝ x y = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans him
      simp [x, y, sq, Complex.mul_im]; ring
    linarith
  have hx_sq : ‖x‖ ^ 2 = 2⁻¹ := by linarith
  have hy_sq : ‖y‖ ^ 2 = 2⁻¹ := by linarith
  let u : EuclideanSpace ℝ (Fin (m + 2)) := Real.sqrt 2 • x
  let v : EuclideanSpace ℝ (Fin (m + 2)) := Real.sqrt 2 • y
  have hu_norm : ‖u‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num), hx_sq]
    norm_num
  have hv_norm : ‖v‖ = 1 := by
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
      Real.sq_sqrt (by norm_num), hy_sq]
    norm_num
  have huv : inner ℝ u v = 0 := by
    simp only [u, v, real_inner_smul_left, real_inner_smul_right, hquad_im, mul_zero]
  let w : TauCeti.stiefel (EuclideanSpace ℝ (Fin (m + 2))) 2 :=
    ⟨![u, v], mem_stiefel_two_iff.2 ⟨hu_norm, hv_norm, huv⟩⟩
  refine ⟨w, ComplexQuadric.ext ?_⟩
  rw [toProj_stiefelToQuadric, toProj_mk]
  congr 1; ext1; ext i
  rw [stiefelVec_apply]
  simp only [w, _root_.Matrix.cons_val_zero, _root_.Matrix.cons_val_one, u, v, PiLp.smul_apply,
    smul_eq_mul, Complex.ofReal_mul, x, y]
  apply Complex.ext
  · simp [Complex.mul_re]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]
  · simp [Complex.mul_im]
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    rw [Real.sq_sqrt (by norm_num)]

/-- `ComplexQuadric m` is path-connected for every `m ≥ 1`. -/
theorem pathConnectedSpace_of_one_le (m : ℕ) (hm : 1 ≤ m) :
    PathConnectedSpace (ComplexQuadric m) := by
  have hE : 3 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    rw [finrank_euclideanSpace_fin]; omega
  exact @Function.Surjective.pathConnectedSpace _ _ _ _ (pathConnectedSpace_stiefel_two hE)
    (stiefelToQuadric m) (surjective_stiefelToQuadric m) (continuous_stiefelToQuadric m)

/-- `ComplexQuadric m` is connected for every `m ≥ 1`. -/
theorem connectedSpace_of_one_le (m : ℕ) (hm : 1 ≤ m) :
    ConnectedSpace (ComplexQuadric m) :=
  (pathConnectedSpace_of_one_le m hm).connectedSpace

/-- Sharpness at `m = 0`: the `0`-dimensional quadric `Q⁰ ⊂ ℂP¹` consists of two distinct
points `[1 : i]` and `[1 : -i]`, hence is not connected. -/
theorem not_connectedSpace_zero : ¬ ConnectedSpace (ComplexQuadric 0) := by
  intro hc
  let vMinus : EuclideanSpace ℂ (Fin 2) :=
    ((Real.sqrt 2 : ℂ)⁻¹) • (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
      Complex.I • EuclideanSpace.single (1 : Fin 2) (1 : ℂ))
  have hvMinus_mem : vMinus ∈ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
    rw [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : vMinus 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [vMinus]
    have h1 : vMinus 1 = -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by simp [vMinus]
    rw [h0, h1, norm_neg, norm_mul, Complex.norm_I, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hvMinus_quad : quadricForm 0 vMinus = 0 := by
    rw [quadricForm_apply, Fin.sum_univ_two]
    have h0 : vMinus 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [vMinus]
    have h1 : vMinus 1 = -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by simp [vMinus]
    rw [h0, h1, neg_sq, mul_pow, Complex.I_sq]
    ring
  let pPlus : ComplexQuadric 0 := basePoint 0
  let pMinus : ComplexQuadric 0 := mk 0 ⟨vMinus, hvMinus_mem⟩ hvMinus_quad
  have hne : pPlus ≠ pMinus := by
    intro heq
    dsimp only [pPlus, pMinus] at heq
    rw [basePoint, mk_eq_mk_iff] at heq
    obtain ⟨c, hc_eq⟩ := heq
    have h0 := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ u.1 0) hc_eq
    have h1 := congrArg (fun u : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦ u.1 1) hc_eq
    have hs : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    have hc0 : (c : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ)⁻¹ := by
      simpa [vMinus, baseVec_apply_zero] using h0
    have hc_one : (c : ℂ) = 1 := mul_right_cancel₀ hs (hc0.trans (one_mul _).symm)
    have hc1 : (c : ℂ) * -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) =
        (Real.sqrt 2 : ℂ)⁻¹ * Complex.I := by
      simpa [vMinus, baseVec_apply_one] using h1
    rw [hc_one, one_mul] at hc1
    have hI : -Complex.I = Complex.I := mul_left_cancel₀ hs (by linear_combination hc1)
    have him := congrArg Complex.im hI
    norm_num at him
  have hall : ∀ q : ComplexQuadric 0, q = pPlus ∨ q = pMinus := fun q ↦ by
    obtain ⟨z, hz, rfl⟩ := mk_surjective 0 q
    have hz_sum : z.1 0 ^ 2 + z.1 1 ^ 2 = 0 := by
      simpa [quadricForm_apply, Fin.sum_univ_two] using hz
    have hfac : (z.1 0 + Complex.I * z.1 1) * (z.1 0 - Complex.I * z.1 1) = 0 := by
      rw [show (z.1 0 + Complex.I * z.1 1) * (z.1 0 - Complex.I * z.1 1) =
          z.1 0 ^ 2 - Complex.I ^ 2 * z.1 1 ^ 2 by ring,
        Complex.I_sq, neg_one_mul, sub_neg_eq_add, hz_sum]
    have hnorm : ‖z.1 0‖ ^ 2 + ‖z.1 1‖ ^ 2 = 1 := by
      have hsq : ‖z.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 z.2, one_pow]
      rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    rcases mul_eq_zero.1 hfac with hadd | hsub
    · left
      have hz0 : z.1 0 = -(Complex.I * z.1 1) := eq_neg_of_add_eq_zero_left hadd
      have h0n : ‖z.1 0‖ = ‖z.1 1‖ := by rw [hz0, norm_neg, norm_mul, Complex.norm_I, one_mul]
      have hz1_sq : 2 * ‖z.1 1‖ ^ 2 = 1 := by rw [h0n] at hnorm; linarith
      have hc_norm : ‖(Real.sqrt 2 : ℂ) * z.1 0‖ = 1 := by
        refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
          Real.sq_sqrt (by norm_num), h0n, hz1_sq, one_pow]
      refine (mk_eq_mk_iff 0 hz (quadricForm_baseVec 0)).2 ⟨⟨(Real.sqrt 2 : ℂ) * z.1 0,
        mem_sphere_zero_iff_norm.2 hc_norm⟩, Subtype.ext (by
          ext i; fin_cases i
          · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            change ((Real.sqrt 2 : ℂ) * z.1 0) * baseVec 0 0 = z.1 0
            rw [baseVec_apply_zero]
            field_simp [hs]
          · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            change ((Real.sqrt 2 : ℂ) * z.1 0) * baseVec 0 1 = z.1 1
            rw [baseVec_apply_one, hz0]
            calc ((Real.sqrt 2 : ℂ) * -(Complex.I * z.1 1)) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
                = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
                    (-(Complex.I * Complex.I) * z.1 1) := by ring
              _ = z.1 1 := by rw [mul_inv_cancel₀ hs, Complex.I_mul_I, neg_neg, one_mul, one_mul])⟩
    · right
      have hz0 : z.1 0 = Complex.I * z.1 1 := sub_eq_zero.1 hsub
      have h0n : ‖z.1 0‖ = ‖z.1 1‖ := by rw [hz0, norm_mul, Complex.norm_I, one_mul]
      have hz1_sq : 2 * ‖z.1 1‖ ^ 2 = 1 := by rw [h0n] at hnorm; linarith
      have hc_norm : ‖(Real.sqrt 2 : ℂ) * z.1 0‖ = 1 := by
        refine sq_eq_sq₀ (norm_nonneg _) zero_le_one |>.mp ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow,
          Real.sq_sqrt (by norm_num), h0n, hz1_sq, one_pow]
      refine (mk_eq_mk_iff 0 hz hvMinus_quad).2 ⟨⟨(Real.sqrt 2 : ℂ) * z.1 0,
        mem_sphere_zero_iff_norm.2 hc_norm⟩, Subtype.ext (by
          ext i; fin_cases i
          · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            change ((Real.sqrt 2 : ℂ) * z.1 0) * vMinus 0 = z.1 0
            have h0 : vMinus 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [vMinus]
            rw [h0]
            field_simp [hs]
          · have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
            change ((Real.sqrt 2 : ℂ) * z.1 0) * vMinus 1 = z.1 1
            have h1 : vMinus 1 = -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by simp [vMinus]
            rw [h1, hz0]
            calc ((Real.sqrt 2 : ℂ) * (Complex.I * z.1 1)) *
                  -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
                = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) *
                    (-(Complex.I * Complex.I) * z.1 1) := by ring
              _ = z.1 1 := by
                rw [mul_inv_cancel₀ hs, Complex.I_mul_I, neg_neg, one_mul, one_mul])⟩
  have hcompl : ({pPlus} : Set (ComplexQuadric 0))ᶜ = {pMinus} := by
    ext q
    simp only [mem_compl_iff, mem_singleton_iff]
    rcases hall q with rfl | rfl
    · simp [hne]
    · simp [hne.symm]
  have hclopen : IsClopen ({pPlus} : Set (ComplexQuadric 0)) :=
    ⟨isClosed_singleton, isClosed_compl_iff.1 (hcompl ▸ isClosed_singleton)⟩
  rcases isClopen_iff.1 hclopen with h0 | h1
  · exact Set.singleton_ne_empty pPlus h0
  · exact hne.symm (mem_singleton_iff.1 (h1 ▸ mem_univ pMinus))

end ComplexQuadric
