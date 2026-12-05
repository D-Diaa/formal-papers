module

public import PaperLib.Geometry.SpaceForm.LambdaBall
public import PaperLib.Geometry.SpaceForm.RadialArea.Conformal
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Lambert Azimuthal Equal-Area Projections of Constant-Curvature Surfaces

Explicit spherical and hyperbolic Lambert azimuthal equal-area projections between the Euclidean
plane `EuclideanSpace ℝ (Fin 2)` and the two-dimensional constant-curvature model spaces
`SpaceForm.SphereSpace 2 c` ($c > 0$) and `SpaceForm.HyperbolicSpace 2 c` ($c < 0$), together
with explicit inverses, geodesic radial distance formulas, $\mathrm{O}(2)$-equivariance, exact
$2$-dimensional Euclidean Hausdorff measure preservation on all measurable subsets via factorization
through stereographic/Poincaré conformal charts and Jacobian cancellation, and flat curvature limits
as $c \to 0$.

## Main declarations

* **Spherical Lambert projection (`c > 0`)**: `SpaceForm.sphereLambert`,
  `SpaceForm.sphereLambert_def`, `SpaceForm.coe_val_sphereLambert`,
  `SpaceForm.sphereLambert_zero`, `SpaceForm.sphereLambert_ne_northPole`,
  `SpaceForm.sphereLambertInv`, `SpaceForm.sphereLambertInv_def`,
  `SpaceForm.sphereLambertInv_neg_northPole`, `SpaceForm.norm_sphereLambertInv_lt`,
  `SpaceForm.sphereLambertInv_sphereLambert`, `SpaceForm.sphereLambert_sphereLambertInv`,
  `SpaceForm.injectiveOn_sphereLambert`, `SpaceForm.continuousOn_sphereLambert`,
  `SpaceForm.continuousOn_sphereLambertInv`, `SpaceForm.measurable_sphereLambert`,
  `SpaceForm.measurable_sphereLambertInv`, `SpaceForm.dist_neg_northPole_sphereLambert`,
  `SpaceForm.sphereEquatorialIsometry`, `SpaceForm.sphereLambert_ofLinearIsometryEquiv`,
  `SpaceForm.euclideanHausdorffMeasure_sphereLambert_image`,
  `SpaceForm.map_volume_restrict_sphereLambert`.
* **Hyperbolic Lambert projection (`c < 0`)**: `SpaceForm.hyperbolicLambert`,
  `SpaceForm.hyperbolicLambert_def`, `SpaceForm.coe_toHyperboloid_hyperbolicLambert`,
  `SpaceForm.hyperbolicLambert_zero`, `SpaceForm.hyperbolicLambertInv`,
  `SpaceForm.hyperbolicLambertInv_def`, `SpaceForm.hyperbolicLambertInv_origin`,
  `SpaceForm.hyperbolicLambertInv_hyperbolicLambert`,
  `SpaceForm.hyperbolicLambert_hyperbolicLambertInv`, `SpaceForm.hyperbolicLambertEquiv`,
  `SpaceForm.dist_origin_hyperbolicLambert`,
  `SpaceForm.dist_origin_hyperbolicLambert_eq_arcosh`,
  `SpaceForm.hyperbolicLambert_ofSpatialIsometry`,
  `SpaceForm.euclideanHausdorffMeasure_hyperbolicLambert_image`,
  `SpaceForm.map_volume_hyperbolicLambert`.
* **Curvature $c \to 0$ limits**:
  `SpaceForm.tendsto_toScaledSphere_sphereLambert`, `SpaceForm.tendsto_hyperbolicLambert_zero`.
-/

public section
open PaperLib.Geometry.Hyperbolic
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace SpaceForm

/-! ### Private Ambient Coordinate, Measurability, and Radial-Map Helpers -/

private lemma measurable_of_continuousOn_compl_const {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} {s : Set X} (hs : MeasurableSet s) (hc : ContinuousOn f s)
    (y₀ : Y) (hcompl : ∀ x ∉ s, f x = y₀) : Measurable f := by
  intro t ht
  have h1 : MeasurableSet (Subtype.val '' (s.domRestrict f ⁻¹' t)) :=
    (MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr
      ((continuousOn_iff_continuous_domRestrict.mp hc).measurable ht)
  have h2 : MeasurableSet (sᶜ ∩ f ⁻¹' t) := by
    by_cases hy : y₀ ∈ t
    · rw [inter_eq_left.mpr fun x hx ↦ by rw [mem_preimage, hcompl x hx]; exact hy]; exact hs.compl
    · have h0 : sᶜ ∩ f ⁻¹' t = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy (hcompl x hx.1 ▸ hx.2)
      exact h0 ▸ MeasurableSet.empty
  have hunion : f ⁻¹' t = (Subtype.val '' (s.domRestrict f ⁻¹' t)) ∪ (sᶜ ∩ f ⁻¹' t) := by
    ext x; refine ⟨fun hx ↦ ?_, by rintro (⟨⟨x, _⟩, hx, rfl⟩ | ⟨_, hx⟩) <;> exact hx⟩
    by_cases hxs : x ∈ s; exacts [Or.inl ⟨⟨x, hxs⟩, hx, rfl⟩, Or.inr ⟨hxs, hx⟩]
  rw [hunion]; exact h1.union h2

private def projFirst (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin n ↦ x i.castSucc)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }

private lemma lift_smul {n : ℕ} (a : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift (a • y) = a • sphereEquatorialLift y := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def]

private lemma lift_add {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    sphereEquatorialLift (x + y) = sphereEquatorialLift x + sphereEquatorialLift y := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def]

private lemma projFirst_lift {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    projFirst n (sphereEquatorialLift y) = y := by ext i; simp [projFirst, sphereEquatorialLift_def]

private lemma projFirst_single_last (n : ℕ) :
    projFirst n (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by ext i; simp [projFirst]

private lemma inner_lift_single_last {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪sphereEquatorialLift y, EuclideanSpace.single (Fin.last n) (1 : ℝ)⟫ = 0 := by
  simpa [SphereSpace.coe_val_northPole] using inner_sphereEquatorialLift_northPole (c := 1) y

private lemma inner_single_last_lift {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single (Fin.last n) (1 : ℝ), sphereEquatorialLift y⟫ = 0 := by
  rw [real_inner_comm]; exact inner_lift_single_last y

private lemma lift_zero (n : ℕ) : sphereEquatorialLift (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [sphereEquatorialLift_def]

private lemma continuous_sphereEquatorialLift {n : ℕ} :
    Continuous (sphereEquatorialLift (n := n)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show sphereEquatorialLift u - sphereEquatorialLift v = sphereEquatorialLift (u - v) from by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def],
      norm_sphereEquatorialLift]).continuous

private lemma vec_decomp_last {n : ℕ} (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x = sphereEquatorialLift (projFirst n x) +
      x (Fin.last n) • EuclideanSpace.single (Fin.last n) 1 := by
  ext i; refine Fin.lastCases ?_ ?_ i <;> simp [sphereEquatorialLift_def, projFirst]

private lemma norm_sq_lift_add_last {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (z : ℝ) :
    ‖sphereEquatorialLift v + z • EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ^ 2 =
      ‖v‖ ^ 2 + z ^ 2 := by
  rw [@norm_add_sq_real, inner_smul_right, inner_lift_single_last, mul_zero, mul_zero, add_zero,
    norm_sphereEquatorialLift, norm_smul, PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs, sq_abs]

private lemma pyth_projFirst_last {n : ℕ} {c : ℝ} (x : SphereSpace n c) :
    ‖projFirst n x.val‖ ^ 2 + ((x.val : EuclideanSpace ℝ (Fin (n + 1))) (Fin.last n)) ^ 2 = 1 := by
  have hdec := congrArg (fun v ↦ ‖v‖ ^ 2) (vec_decomp_last (x.val : EuclideanSpace ℝ (Fin (n + 1))))
  rwa [x.norm_val, one_pow, norm_sq_lift_add_last, eq_comm] at hdec

private lemma continuous_sphereSpace_val (n : ℕ) (c : ℝ) :
    Continuous (fun x : SphereSpace n c ↦ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) := by
  simpa only [comp_def, SphereSpace.toSphereHomeomorph_apply] using
    continuous_subtype_val.comp (SphereSpace.toSphereHomeomorph n c).continuous

private lemma continuousOn_mk_sphereSpace {n : ℕ} {c : ℝ} {X : Type*} [TopologicalSpace X]
    {S : Set X} {f : X → SphereSpace n c}
    (hf : ContinuousOn (fun x ↦ ((f x).val : EuclideanSpace ℝ (Fin (n + 1)))) S) :
    ContinuousOn f S := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  exact ((SphereSpace.toSphereHomeomorph n c).symm.continuous.comp
    (hf.subtype_mk fun x ↦ (f x.1).val.2)).congr fun x ↦ by
      apply SphereSpace.ext; apply Subtype.ext
      simp [SphereSpace.toSphereHomeomorph_symm_apply]

private lemma sphere_mem_of_lift_add_last {v : EuclideanSpace ℝ (Fin 2)} {z : ℝ}
    (h : ‖v‖ ^ 2 + z ^ 2 = 1) :
    sphereEquatorialLift v + z • EuclideanSpace.single (Fin.last 2) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    norm_sq_lift_add_last, h]

private lemma euclideanHausdorffMeasure_singleton_sphere {c : ℝ} (x : SphereSpace 2 c) :
    (μHE[2] : Measure (SphereSpace 2 c)) {x} = 0 := by
  have := MeasureTheory.Measure.nullSingletonClass_hausdorff
    (SphereSpace 2 c) (by norm_num : (0 : ℝ) < ((2 : ℕ) : ℝ))
  rw [Measure.euclideanHausdorffMeasure_def, smul_apply, measure_singleton, smul_zero]

private lemma mul_norm_sq_lt_four {c : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hu : ‖u‖ < 2 / Real.sqrt c) : c * ‖u‖ ^ 2 < 4 := by
  have hs := Real.sqrt_pos.mpr hc
  have h1 : ‖u‖ * Real.sqrt c < 2 := (lt_div_iff₀ hs).mp hu
  have h2 : (‖u‖ * Real.sqrt c) ^ 2 < 2 ^ 2 :=
    sq_lt_sq' (by linarith [mul_nonneg (norm_nonneg u) hs.le]) h1
  rw [mul_pow, Real.sq_sqrt hc.le] at h2; linarith

private def radialDiscMap (a k : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (a / Real.sqrt (1 - k * ‖u‖ ^ 2)) • u

private def radialDiscDeriv (a k : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let s := Real.sqrt (1 - k * ‖u‖ ^ 2)
  (a / s) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    (a * k / s ^ 3) • (innerSL ℝ u).smulRight u

private lemma injOn_radialDiscMap {a k : ℝ} (ha : 0 < a) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ u ∈ S, 0 < 1 - k * ‖u‖ ^ 2) : InjOn (radialDiscMap a k) S := by
  intro u hu v hv heq
  have hu_pos := hS u hu; have hv_pos := hS v hv
  have hsu := Real.sqrt_pos.mpr hu_pos; have hsv := Real.sqrt_pos.mpr hv_pos
  have hnorm : a * ‖u‖ / Real.sqrt (1 - k * ‖u‖ ^ 2) =
      a * ‖v‖ / Real.sqrt (1 - k * ‖v‖ ^ 2) := by
    have hn := congrArg norm heq
    simp only [radialDiscMap, norm_smul, Real.norm_of_nonneg (div_pos ha hsu).le,
      Real.norm_of_nonneg (div_pos ha hsv).le] at hn
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hn
  have hsq_mul : ‖u‖ ^ 2 * (1 - k * ‖v‖ ^ 2) = ‖v‖ ^ 2 * (1 - k * ‖u‖ ^ 2) := by
    have h0 := congrArg (· / a) hnorm; field_simp [ha.ne'] at h0
    have h2 := congrArg (· ^ 2) h0
    rw [div_pow, mul_pow, Real.sq_sqrt hv_pos.le,
      Real.sq_sqrt (by linarith : 0 ≤ 1 - ‖u‖ ^ 2 * k),
      div_eq_iff (by linarith : 1 - ‖u‖ ^ 2 * k ≠ 0)] at h2
    linarith
  have hnorm_eq : ‖u‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp (by linarith)
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (div_pos ha hsu).ne'
    (by simpa [radialDiscMap, hnorm_eq] using heq)

private lemma hasFDerivAt_radialDiscMap (a k : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < 1 - k * ‖u‖ ^ 2) :
    HasFDerivAt (radialDiscMap a k) (radialDiscDeriv a k u) u := by
  set s := Real.sqrt (1 - k * ‖u‖ ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - k * ‖x‖ ^ 2)
      (-(2 * k) • innerSL ℝ u) u := by
    refine (((hasFDerivAt_id u).norm_sq.const_mul k).const_sub 1).congr_fderiv ?_
    ext v; simp; ring
  have hsqrt : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt (1 - k * ‖x‖ ^ 2))
      ((-k / s) • innerSL ℝ u) u := by
    refine (hg.sqrt hu.ne').congr_fderiv ?_; ext v
    simp only [smul_apply, smul_eq_mul, coe_innerSL_apply]; dsimp only [s]; field_simp [hs.ne']
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ a / Real.sqrt (1 - k * ‖x‖ ^ 2))
      ((a * k / s ^ 3) • innerSL ℝ u) u := by
    refine (((hasFDerivAt_inv hs.ne').comp u hsqrt).const_mul a).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, coe_innerSL_apply]
    dsimp only [s]; field_simp [hs.ne']
  refine (hinv.smul (hasFDerivAt_id u)).congr_fderiv ?_; ext v
  simp only [radialDiscDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  dsimp only [s]; ring

private lemma det_radialDiscDeriv (a k : ℝ) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : 0 < 1 - k * ‖u‖ ^ 2) :
    (radialDiscDeriv a k u).det = a ^ 2 / (1 - k * ‖u‖ ^ 2) ^ 2 := by
  set s := Real.sqrt (1 - k * ‖u‖ ^ 2); have hs : 0 < s := Real.sqrt_pos.mpr hu
  have hs2 : s ^ 2 = 1 - k * ‖u‖ ^ 2 := Real.sq_sqrt hu.le
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hdet : (radialDiscDeriv a k u).det =
      (LinearMap.toMatrix b b (radialDiscDeriv a k u :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).det :=
    (LinearMap.det_toMatrix b _).symm
  rw [hdet, Matrix.det_fin_two]
  have hent : ∀ i j : Fin 2,
      LinearMap.toMatrix b b (radialDiscDeriv a k u :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) i j =
        (if i = j then a / s else 0) + (a * k / s ^ 3) * u j * u i := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    change (b.repr (radialDiscDeriv a k u (b j))) i = _
    have hbj : b j = EuclideanSpace.single j 1 := PiLp.basisFun_apply 2 ℝ (Fin 2) j
    simp [b, hbj, radialDiscDeriv, EuclideanSpace.inner_single_right, PiLp.single_apply]; ring
  rw [hent 0 0, hent 1 1, hent 0 1, hent 1 0]
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  calc (a / s + a * k / s ^ 3 * u 0 * u 0) * (a / s + a * k / s ^ 3 * u 1 * u 1) -
        a * k / s ^ 3 * u 1 * u 0 * (a * k / s ^ 3 * u 0 * u 1)
      = (a / s) * (a / s + (a * k / s ^ 3) * (u 0 ^ 2 + u 1 ^ 2)) := by ring
    _ = (a / s) * (a / s + (a * k / s ^ 3) * ‖u‖ ^ 2) := by rw [← hnorm]
    _ = a ^ 2 / s ^ 4 := by field_simp [hs.ne']; rw [hs2]; ring
    _ = a ^ 2 / (1 - k * ‖u‖ ^ 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]

private lemma volume_eq_muHE2 :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 2))) = volume := by
  simpa [finrank_euclideanSpace_fin] using
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d := 2)

private lemma lintegral_radialDiscMap_cancel {a k : ℝ} (ha : 0 < a)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S)
    (hdisc : ∀ u ∈ S, 0 < 1 - k * ‖u‖ ^ 2) {g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞}
    (hg : ∀ u ∈ S, g (radialDiscMap a k u) = ENNReal.ofReal ((1 - k * ‖u‖ ^ 2) ^ 2 / a ^ 2)) :
    ∫⁻ w in radialDiscMap a k '' S, g w ∂μHE[2] = μHE[2] S := by
  rw [volume_eq_muHE2, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    hS.isClosed.measurableSet (fun u hu ↦
      (hasFDerivAt_radialDiscMap a k (hdisc u hu)).hasFDerivWithinAt)
    (injOn_radialDiscMap ha hdisc)]
  calc ∫⁻ u in S, ENNReal.ofReal |(radialDiscDeriv a k u).det| * g (radialDiscMap a k u)
      = ∫⁻ u in S, 1 := setLIntegral_congr_fun hS.isClosed.measurableSet fun u hu ↦ by
        have hdu := hdisc u hu
        rw [det_radialDiscDeriv a k hdu, abs_of_nonneg (by positivity), hg u hu,
          ← ENNReal.ofReal_mul (by positivity),
          show (a ^ 2 / (1 - k * ‖u‖ ^ 2) ^ 2) * ((1 - k * ‖u‖ ^ 2) ^ 2 / a ^ 2) = 1 by
            field_simp [ha.ne', hdu.ne'], ENNReal.ofReal_one]
    _ = volume S := setLIntegral_one S

private lemma measure_image_exhaustion {Y : Type*}
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : EuclideanSpace ℝ (Fin 2) → Y} {finv : Y → EuclideanSpace ℝ (Fin 2)}
    (hfinv : Measurable finv) (B : ℕ → Set (EuclideanSpace ℝ (Fin 2)))
    (hB_mono : Monotone B) (hB_cpt : ∀ k, IsCompact (B k))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) (hS_sub : S ⊆ ⋃ k, B k)
    (hleft : ∀ k, ∀ u ∈ B k, finv (f u) = u)
    (hcomp : ∀ k, ∀ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact K → K ⊆ B k → μHE[2] (f '' K) = μHE[2] K) :
    μHE[2] (f '' S) = μHE[2] S := by
  have hS_eq : S = ⋃ k : ℕ, S ∩ B k := by rw [← inter_iUnion, inter_eq_left.mpr hS_sub]
  have hmono_S : Monotone (fun k : ℕ ↦ S ∩ B k) :=
    fun _ _ h ↦ inter_subset_inter_right S (hB_mono h)
  have hmono_img : Monotone (fun k : ℕ ↦ f '' (S ∩ B k)) := fun _ _ h ↦ image_mono (hmono_S h)
  have hpiece : ∀ k : ℕ, μHE[2] (f '' (S ∩ B k)) = μHE[2] (S ∩ B k) := fun k ↦ by
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := (μHE[2]).restrict (B k)
    let μ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.map finv ((μHE[2] : Measure Y).restrict (f '' B k))
    have hμ₁_fin : IsFiniteMeasure μ₁ := ⟨by
      rw [Measure.restrict_apply_univ, volume_eq_muHE2]; exact (hB_cpt k).measure_lt_top⟩
    have hμ₂_eq : ∀ {U : Set (EuclideanSpace ℝ (Fin 2))}, MeasurableSet U →
        μ₂ U = μHE[2] (f '' (U ∩ B k)) := fun {U} hU ↦ by
      rw [Measure.map_apply hfinv hU, Measure.restrict_apply (hfinv hU)]
      congr 1; ext y; constructor
      · rintro ⟨hyU, u, huB, rfl⟩
        exact ⟨u, ⟨by rwa [mem_preimage, hleft k u huB] at hyU, huB⟩, rfl⟩
      · rintro ⟨u, ⟨huU, huB⟩, rfl⟩; exact ⟨by rwa [mem_preimage, hleft k u huB], u, huB, rfl⟩
    have hμ_closed : ∀ F : Set (EuclideanSpace ℝ (Fin 2)), IsClosed F → μ₁ F = μ₂ F := fun F hF ↦ by
      rw [Measure.restrict_apply hF.measurableSet, hμ₂_eq hF.measurableSet]
      exact (hcomp k (F ∩ B k) ((hB_cpt k).inter_left hF) inter_subset_right).symm
    have hμ_eq : μ₁ = μ₂ := MeasureTheory.ext_of_generate_finite {s | IsClosed s}
      (by rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 2)),
        borel_eq_generateFrom_isClosed])
      isPiSystem_isClosed hμ_closed (hμ_closed univ isClosed_univ)
    have hU := congrArg (fun m : Measure (EuclideanSpace ℝ (Fin 2)) ↦ m S) hμ_eq
    rw [Measure.restrict_apply hS, hμ₂_eq hS] at hU; exact hU.symm
  calc μHE[2] (f '' S) = μHE[2] (⋃ k : ℕ, f '' (S ∩ B k)) := by conv_lhs => rw [hS_eq, image_iUnion]
    _ = ⨆ k : ℕ, μHE[2] (f '' (S ∩ B k)) := hmono_img.measure_iUnion
    _ = ⨆ k : ℕ, μHE[2] (S ∩ B k) := iSup_congr hpiece
    _ = μHE[2] (⋃ k : ℕ, S ∩ B k) := hmono_S.measure_iUnion.symm
    _ = μHE[2] S := by rw [← hS_eq]

/-! ### Section 1: Spherical Lambert Azimuthal Projection (`c > 0`) -/

private lemma sphereLambert_unit_norm {c : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hc : 0 < c) (hu : ‖u‖ < 2 / Real.sqrt c) :
    ‖(Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u‖ ^ 2 +
      (c * ‖u‖ ^ 2 / 2 - 1) ^ 2 = 1 := by
  have hsq := mul_norm_sq_lt_four hc hu
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (by linarith)]; ring

/-- Spherical Lambert azimuthal equal-area projection `Metric.ball 0 (2 / √c) → SphereSpace 2 c`
for `0 < c`, mapping `0` to `-SphereSpace.northPole` and preserving area (`μHE[2]`). Totalized to
`-SphereSpace.northPole` outside the open disc `0 < c ∧ ‖u‖ < 2 / √c`. -/
def sphereLambert (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : SphereSpace 2 c :=
  if h : 0 < c ∧ ‖u‖ < 2 / Real.sqrt c then
    ⟨⟨sphereEquatorialLift ((Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) +
        (c * ‖u‖ ^ 2 / 2 - 1) • EuclideanSpace.single (Fin.last 2) 1,
      sphere_mem_of_lift_add_last (sphereLambert_unit_norm h.1 h.2)⟩⟩
  else -SphereSpace.northPole

/-- Definitional ambient vector formula for `SpaceForm.sphereLambert`. -/
theorem sphereLambert_def (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ((sphereLambert c u).val : EuclideanSpace ℝ (Fin 3)) =
      if 0 < c ∧ ‖u‖ < 2 / Real.sqrt c then
        sphereEquatorialLift ((Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) +
          (c * ‖u‖ ^ 2 / 2 - 1) • EuclideanSpace.single (Fin.last 2) 1
      else ((-SphereSpace.northPole : SphereSpace 2 c).val : EuclideanSpace ℝ (Fin 3)) := by
  dsimp only [sphereLambert]; split_ifs <;> rfl

/-- Explicit ambient coordinates of `sphereLambert c u` inside the domain disc. -/
theorem coe_val_sphereLambert {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < 2 / Real.sqrt c) :
    ((sphereLambert c u).val : EuclideanSpace ℝ (Fin 3)) =
      sphereEquatorialLift ((Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) +
        (c * ‖u‖ ^ 2 / 2 - 1) • EuclideanSpace.single (Fin.last 2) 1 := by
  rw [sphereLambert_def, ite_eq_left ⟨hc, hu⟩]

/-- Totalization fallback of `sphereLambert` outside the domain `0 < c ∧ ‖u‖ < 2 / √c`. -/
theorem sphereLambert_of_not {c : ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ (0 < c ∧ ‖u‖ < 2 / Real.sqrt c)) : sphereLambert c u = -SphereSpace.northPole := by
  rw [sphereLambert, dite_eq_right h]

@[simp, grind =] theorem sphereLambert_zero (c : ℝ) :
    sphereLambert c 0 = -SphereSpace.northPole := by
  apply SphereSpace.ext; apply Subtype.ext; rw [sphereLambert_def]; split_ifs
  · simp [lift_zero, SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole]
  · rfl

/-- On the open disc `Metric.ball 0 (2 / √c)`, `sphereLambert c` never reaches `northPole`. -/
theorem sphereLambert_ne_northPole {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < 2 / Real.sqrt c) : sphereLambert c u ≠ SphereSpace.northPole := fun heq ↦ by
  have hlast := congrArg (fun x : SphereSpace 2 c ↦
    (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)) heq
  rw [coe_val_sphereLambert hc hu, SphereSpace.coe_val_northPole] at hlast
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereEquatorialLift_def, Fin.snoc_last,
    PiLp.single_apply, ↓reduceIte, mul_one, zero_add] at hlast
  linarith [mul_norm_sq_lt_four hc hu]

/-- Inverse spherical Lambert projection `SphereSpace 2 c → Metric.ball 0 (2 / √c)`, sending
`x ≠ northPole` (with `0 < c`, equivalently `x_2 < 1`) to `√(2 / (c * (1 - x_2))) • (x_0, x_1)`,
and `0` otherwise. -/
def sphereLambertInv (c : ℝ) (x : SphereSpace 2 c) : EuclideanSpace ℝ (Fin 2) :=
  let z := (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)
  if 0 < c ∧ z < 1 then
    Real.sqrt (2 / (c * (1 - z))) •
      WithLp.toLp 2 (fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc)
  else 0

/-- Definitional unfolding of `SpaceForm.sphereLambertInv`. -/
theorem sphereLambertInv_def (c : ℝ) (x : SphereSpace 2 c) :
    sphereLambertInv c x =
      let z := (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)
      if 0 < c ∧ z < 1 then
        Real.sqrt (2 / (c * (1 - z))) •
          WithLp.toLp 2 (fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc)
      else 0 := by rfl

private lemma last_lt_one_of_ne_northPole {c : ℝ} {x : SphereSpace 2 c}
    (hx : x ≠ SphereSpace.northPole) : (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) < 1 := by
  have hpyth := pyth_projFirst_last x
  refine lt_of_le_of_ne (by nlinarith [sq_nonneg ‖projFirst 2 x.val‖]) fun heq ↦ hx ?_
  have hp0 : projFirst 2 x.val = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [heq, one_pow] at hpyth; linarith))
  apply SphereSpace.ext; apply Subtype.ext
  rw [vec_decomp_last (x.val : EuclideanSpace ℝ (Fin 3)), hp0, heq, lift_zero, zero_add, one_smul,
    SphereSpace.coe_val_northPole]

/-- Explicit value of `sphereLambertInv c x` for `0 < c` and `x ≠ SphereSpace.northPole`. -/
theorem sphereLambertInv_of_ne_northPole {c : ℝ} (hc : 0 < c) {x : SphereSpace 2 c}
    (hx : x ≠ SphereSpace.northPole) :
    sphereLambertInv c x =
      Real.sqrt (2 / (c * (1 - (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)))) •
        WithLp.toLp 2 (fun i : Fin 2 ↦ (x.val : EuclideanSpace ℝ (Fin 3)) i.castSucc) := by
  rw [sphereLambertInv_def, ite_eq_left ⟨hc, last_lt_one_of_ne_northPole hx⟩]

@[simp, grind =] theorem sphereLambertInv_neg_northPole (c : ℝ) :
    sphereLambertInv c (-SphereSpace.northPole) = 0 := by
  rw [sphereLambertInv_def]; dsimp only; split_ifs
  · ext i; fin_cases i <;> simp [SphereSpace.coe_val_northPole]
  · rfl

@[simp, grind =] theorem sphereLambertInv_northPole (c : ℝ) :
    sphereLambertInv c SphereSpace.northPole = 0 := by
  rw [sphereLambertInv_def]; dsimp only; split_ifs with h
  · exfalso; simp [SphereSpace.coe_val_northPole] at h
  · rfl

/-- Every image point of `sphereLambertInv c` lies in `Metric.ball 0 (2 / √c)` for `0 < c`. -/
theorem norm_sphereLambertInv_lt {c : ℝ} (hc : 0 < c) (x : SphereSpace 2 c) :
    ‖sphereLambertInv c x‖ < 2 / Real.sqrt c := by
  have hs := Real.sqrt_pos.mpr hc
  rw [sphereLambertInv_def]; dsimp only; split_ifs with h
  · set z := (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)
    have h1z : 0 < 1 - z := sub_pos.mpr h.2; have hpyth := pyth_projFirst_last x
    change ‖Real.sqrt (2 / (c * (1 - z))) • projFirst 2 x.val‖ < 2 / Real.sqrt c
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (sq_lt_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hc.le,
      show ‖projFirst 2 x.val‖ ^ 2 = (1 - z) * (1 + z) by linarith]
    calc 2 / (c * (1 - z)) * ((1 - z) * (1 + z)) = 2 * (1 + z) / c := by
          field_simp [hc.ne', h1z.ne']
      _ < 2 ^ 2 / c := by gcongr; linarith [h.2]
  · rw [norm_zero]; positivity

/-- Left-inverse identity `sphereLambertInv c (sphereLambert c u) = u` on `ball 0 (2 / √c)`. -/
theorem sphereLambertInv_sphereLambert {c : ℝ} (hc : 0 < c) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ < 2 / Real.sqrt c) : sphereLambertInv c (sphereLambert c u) = u := by
  rw [sphereLambertInv_of_ne_northPole hc (sphereLambert_ne_northPole hc hu)]
  have hs := Real.sqrt_pos.mpr hc; have hsq := mul_norm_sq_lt_four hc hu
  set r := Real.sqrt (1 - c * ‖u‖ ^ 2 / 4); have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hlast : ((sphereLambert c u).val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) =
      c * ‖u‖ ^ 2 / 2 - 1 := by
    rw [coe_val_sphereLambert hc hu]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereEquatorialLift_def,
      Fin.snoc_last, PiLp.single_apply, ↓reduceIte, mul_one, zero_add]
  have hproj : projFirst 2 (sphereLambert c u).val = (Real.sqrt c * r) • u := by
    rw [coe_val_sphereLambert hc hu, map_add, map_smul, projFirst_lift, projFirst_single_last,
      smul_zero, add_zero]
  change Real.sqrt (2 / (c * (1 - ((sphereLambert c u).val : EuclideanSpace ℝ (Fin 3))
      (Fin.last 2)))) • projFirst 2 (sphereLambert c u).val = u
  rw [hlast, hproj, smul_smul]
  have h1z : 1 - (c * ‖u‖ ^ 2 / 2 - 1) = 2 * r ^ 2 := by
    dsimp only [r]; rw [Real.sq_sqrt (by linarith)]; ring
  rw [h1z, show 2 / (c * (2 * r ^ 2)) = (Real.sqrt c * r)⁻¹ ^ 2 by
    rw [inv_pow, mul_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne', hr.ne'],
    Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hs.le hr.le)),
    inv_mul_cancel₀ (mul_pos hs hr).ne', one_smul]

/-- Right-inverse identity `sphereLambert c (sphereLambertInv c x) = x` away from `northPole`. -/
theorem sphereLambert_sphereLambertInv {c : ℝ} (hc : 0 < c) {x : SphereSpace 2 c}
    (hx : x ≠ SphereSpace.northPole) : sphereLambert c (sphereLambertInv c x) = x := by
  have hlt := norm_sphereLambertInv_lt hc x
  set z := (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)
  have h1z : 0 < 1 - z := sub_pos.mpr (last_lt_one_of_ne_northPole hx)
  have hpyth := pyth_projFirst_last x
  have hu_eq : sphereLambertInv c x =
      Real.sqrt (2 / (c * (1 - z))) • projFirst 2 x.val := sphereLambertInv_of_ne_northPole hc hx
  have hnu : ‖sphereLambertInv c x‖ ^ 2 = 2 * (1 + z) / c := by
    rw [hu_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by positivity), show ‖projFirst 2 x.val‖ ^ 2 = (1 - z) * (1 + z) by linarith]
    field_simp [hc.ne', h1z.ne']
  have hz_eq : c * ‖sphereLambertInv c x‖ ^ 2 / 2 - 1 = z := by rw [hnu]; field_simp [hc.ne']; ring
  have hrad : 1 - c * ‖sphereLambertInv c x‖ ^ 2 / 4 = (1 - z) / 2 := by
    rw [hnu]; field_simp [hc.ne']; ring
  apply SphereSpace.ext; apply Subtype.ext
  rw [coe_val_sphereLambert hc hlt, hz_eq, hrad, hu_eq, smul_smul]
  have hfac : Real.sqrt c * Real.sqrt ((1 - z) / 2) * Real.sqrt (2 / (c * (1 - z))) = 1 := by
    rw [← Real.sqrt_mul hc.le, ← Real.sqrt_mul (by positivity),
      show c * ((1 - z) / 2) * (2 / (c * (1 - z))) = 1 by field_simp [hc.ne', h1z.ne'],
      Real.sqrt_one]
  rw [hfac, one_smul]; exact (vec_decomp_last (x.val : EuclideanSpace ℝ (Fin 3))).symm

/-- Injectivity of `sphereLambert c` on the open disc `Metric.ball 0 (2 / √c)` for `0 < c`. -/
theorem injectiveOn_sphereLambert {c : ℝ} (hc : 0 < c) :
    InjOn (sphereLambert c) (Metric.ball 0 (2 / Real.sqrt c)) := fun u hu v hv heq ↦ by
  rw [mem_ball_zero_iff] at hu hv
  rw [← sphereLambertInv_sphereLambert hc hu, ← sphereLambertInv_sphereLambert hc hv, heq]

/-- Continuity of `sphereLambert c` on the open disc `Metric.ball 0 (2 / √c)` for `0 < c`. -/
theorem continuousOn_sphereLambert {c : ℝ} (hc : 0 < c) :
    ContinuousOn (sphereLambert c) (Metric.ball 0 (2 / Real.sqrt c)) := by
  refine continuousOn_mk_sphereSpace ?_
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      sphereEquatorialLift ((Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) +
        (c * ‖u‖ ^ 2 / 2 - 1) • EuclideanSpace.single (Fin.last 2) (1 : ℝ)) :=
    (continuous_sphereEquatorialLift.comp (((continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div_const 4)))).smul
      continuous_id))).add (((((continuous_const.mul (continuous_norm.pow 2)).div_const 2).sub
      continuous_const).smul continuous_const))
  exact hcont.continuousOn.congr fun u hu ↦ coe_val_sphereLambert hc (mem_ball_zero_iff.mp hu)

/-- Continuity of `sphereLambertInv c` away from `SphereSpace.northPole` for `0 < c`. -/
theorem continuousOn_sphereLambertInv {c : ℝ} (hc : 0 < c) :
    ContinuousOn (sphereLambertInv c) ({SphereSpace.northPole}ᶜ) := by
  have hz : Continuous (fun x : SphereSpace 2 c ↦
      (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)) :=
    (PiLp.continuous_apply 2 _ (Fin.last 2)).comp (continuous_sphereSpace_val 2 c)
  have hcont : ContinuousOn (fun x : SphereSpace 2 c ↦
      Real.sqrt (2 / (c * (1 - (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)))) •
        projFirst 2 x.val) ({SphereSpace.northPole}ᶜ) :=
    ((continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub hz.continuousOn))
      fun x hx ↦ mul_ne_zero hc.ne'
        (sub_pos.mpr (last_lt_one_of_ne_northPole hx)).ne').sqrt).smul
      ((projFirst 2).continuous.comp (continuous_sphereSpace_val 2 c)).continuousOn
  exact hcont.congr fun x hx ↦ sphereLambertInv_of_ne_northPole hc hx

/-- Global Borel measurability of `sphereLambert c` for all `c : ℝ`. -/
theorem measurable_sphereLambert (c : ℝ) : Measurable (sphereLambert c) := by
  by_cases hc : 0 < c
  · exact measurable_of_continuousOn_compl_const isOpen_ball.measurableSet
      (continuousOn_sphereLambert hc) (-SphereSpace.northPole)
      fun u hu ↦ sphereLambert_of_not fun h ↦ hu (mem_ball_zero_iff.mpr h.2)
  · rw [show sphereLambert c = fun _ ↦ -SphereSpace.northPole from
      funext fun u ↦ sphereLambert_of_not fun h ↦ hc h.1]; exact measurable_const

/-- Global Borel measurability of `sphereLambertInv c` for all `c : ℝ`. -/
theorem measurable_sphereLambertInv (c : ℝ) : Measurable (sphereLambertInv c) := by
  by_cases hc : 0 < c
  · refine measurable_of_continuousOn_compl_const
      (isClosed_singleton (x := SphereSpace.northPole)).isOpen_compl.measurableSet
      (continuousOn_sphereLambertInv hc) 0 fun x hx ↦ ?_
    rw [mem_compl_iff, not_not, mem_singleton_iff] at hx; rw [hx, sphereLambertInv_northPole]
  · rw [show sphereLambertInv c = fun _ ↦ 0 from funext fun x ↦ by
      rw [sphereLambertInv_def, ite_eq_right fun h ↦ hc h.1]]; exact measurable_const

/-- Exact geodesic distance from the south pole `-SphereSpace.northPole` under `sphereLambert`:
`dist (-northPole) (sphereLambert c u) = (2 / √c) * arcsin(√c * ‖u‖ / 2)`. -/
theorem dist_neg_northPole_sphereLambert {c : ℝ} (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 2 / Real.sqrt c) :
    dist (-SphereSpace.northPole) (sphereLambert c u) =
      (2 / Real.sqrt c) * Real.arcsin (Real.sqrt c * ‖u‖ / 2) := by
  have hs := Real.sqrt_pos.mpr hc
  have ha_nn : 0 ≤ Real.sqrt c * ‖u‖ / 2 := by positivity
  have ha_lt : Real.sqrt c * ‖u‖ / 2 < 1 := by have h1 := (lt_div_iff₀ hs).mp hu; linarith
  set θ := Real.arcsin (Real.sqrt c * ‖u‖ / 2)
  have hθ_nn : 0 ≤ θ := Real.arcsin_nonneg.mpr ha_nn
  have hθ_lt : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr ha_lt
  have hsin : Real.sin θ = Real.sqrt c * ‖u‖ / 2 := Real.sin_arcsin (by linarith) ha_lt.le
  have hcos2 : Real.cos (2 * θ) = 1 - c * ‖u‖ ^ 2 / 2 := by
    rw [Real.cos_two_mul', show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ], hsin, div_pow, mul_pow, Real.sq_sqrt hc.le]
    ring
  have hinner : ⟪((-SphereSpace.northPole : SphereSpace 2 c).val : EuclideanSpace ℝ (Fin 3)),
      ((sphereLambert c u).val : EuclideanSpace ℝ (Fin 3))⟫ = Real.cos (2 * θ) := by
    rw [SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole, coe_val_sphereLambert hc hu,
      inner_neg_left, inner_add_right, inner_single_last_lift, zero_add, real_inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_left rfl, map_one, hcos2]
    ring
  rw [SphereSpace.dist_eq_of_pos hc, hinner, Real.arccos_cos (by linarith) (by linarith)]
  field_simp [hs.ne']

/-- Lift of a planar orthogonal transformation `e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ...` to an
ambient isometry of `EuclideanSpace ℝ (Fin 3)` fixing the third coordinate axis. -/
def sphereEquatorialIsometry
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := sphereEquatorialLift (e (projFirst 2 x)) +
    x (Fin.last 2) • EuclideanSpace.single (Fin.last 2) 1
  invFun x := sphereEquatorialLift (e.symm (projFirst 2 x)) +
    x (Fin.last 2) • EuclideanSpace.single (Fin.last 2) 1
  map_add' x y := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_add, lift_add]; ring
  map_smul' r x := by
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, map_smul, lift_smul,
      RingHom.id_apply]; ring
  left_inv x := by
    dsimp only; rw [map_add, map_smul, projFirst_lift, projFirst_single_last, smul_zero, add_zero,
      e.symm_apply_apply, show (sphereEquatorialLift (e (projFirst 2 x)) +
        x (Fin.last 2) • EuclideanSpace.single (Fin.last 2) (1 : ℝ)) (Fin.last 2) = x (Fin.last 2)
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereEquatorialLift_def,
          Fin.snoc_last, PiLp.single_apply, ↓reduceIte, mul_one, zero_add]]
    exact (vec_decomp_last x).symm
  right_inv x := by
    dsimp only; rw [map_add, map_smul, projFirst_lift, projFirst_single_last, smul_zero, add_zero,
      e.apply_symm_apply, show (sphereEquatorialLift (e.symm (projFirst 2 x)) +
        x (Fin.last 2) • EuclideanSpace.single (Fin.last 2) (1 : ℝ)) (Fin.last 2) = x (Fin.last 2)
        by simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereEquatorialLift_def,
          Fin.snoc_last, PiLp.single_apply, ↓reduceIte, mul_one, zero_add]]
    exact (vec_decomp_last x).symm
  norm_map' x := by
    change ‖sphereEquatorialLift (e (projFirst 2 x)) +
      x (Fin.last 2) • EuclideanSpace.single (Fin.last 2) 1‖ = ‖x‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_lift_add_last, e.norm_map]
    conv_rhs => rw [vec_decomp_last x, norm_sq_lift_add_last]

@[simp, grind =] theorem sphereEquatorialIsometry_lift
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)) :
    sphereEquatorialIsometry e (sphereEquatorialLift v) = sphereEquatorialLift (e v) := by
  change sphereEquatorialLift (e (projFirst 2 (sphereEquatorialLift v))) +
    sphereEquatorialLift v (Fin.last 2) • EuclideanSpace.single (Fin.last 2) 1 = _
  rw [projFirst_lift, show sphereEquatorialLift v (Fin.last 2) = 0 by
    simp only [sphereEquatorialLift_def, Fin.snoc_last], zero_smul, add_zero]

@[simp, grind =] theorem sphereEquatorialIsometry_single_last
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    sphereEquatorialIsometry e (EuclideanSpace.single (Fin.last 2) 1) =
      EuclideanSpace.single (Fin.last 2) 1 := by
  change sphereEquatorialLift (e (projFirst 2 (EuclideanSpace.single (Fin.last 2) 1))) + _ = _
  rw [projFirst_single_last, map_zero, lift_zero]; simp

/-- General `O(2)`-equivariance of `sphereLambert c` for any ambient linear isometry `E` on `ℝ³`
acting on the equatorial plane via `e` and fixing the north pole axis. -/
theorem sphereLambert_ofLinearIsometryEquiv_of_mapsTo (c : ℝ)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (E : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hE_lift : ∀ v, E (sphereEquatorialLift v) = sphereEquatorialLift (e v))
    (hE_last : E (EuclideanSpace.single (Fin.last 2) 1) = EuclideanSpace.single (Fin.last 2) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    SphereSpace.ofLinearIsometryEquiv E (sphereLambert c u) = sphereLambert c (e u) := by
  apply SphereSpace.ext; apply Subtype.ext
  rw [SphereSpace.coe_val_ofLinearIsometryEquiv, sphereLambert_def, sphereLambert_def, e.norm_map]
  split_ifs
  · rw [map_add, map_smul, hE_lift, map_smul, hE_last]
  · rw [SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole, map_neg, hE_last]

/-- `O(2)`-equivariance of `sphereLambert c`: rotating/reflecting in the plane commutes with
applying `SphereSpace.ofLinearIsometryEquiv (sphereEquatorialIsometry e)`. -/
theorem sphereLambert_ofLinearIsometryEquiv (c : ℝ)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    SphereSpace.ofLinearIsometryEquiv (sphereEquatorialIsometry e) (sphereLambert c u) =
      sphereLambert c (e u) :=
  sphereLambert_ofLinearIsometryEquiv_of_mapsTo c e (sphereEquatorialIsometry e)
    (sphereEquatorialIsometry_lift e) (sphereEquatorialIsometry_single_last e) u

/-! ### Section 2: Exact Spherical Area Preservation (`c > 0`) -/

private def southPoleStereoInv (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : SphereSpace 2 c :=
  ⟨⟨(1 + ‖w‖ ^ 2)⁻¹ •
      ((2 : ℝ) • sphereEquatorialLift w -
        (1 - ‖w‖ ^ 2) • EuclideanSpace.single (Fin.last 2) 1), by
    have ha : 0 < 1 + ‖w‖ ^ 2 := by positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ha.le), mul_pow, @norm_sub_sq_real, inner_smul_left,
      inner_smul_right, inner_lift_single_last, mul_zero, mul_zero, mul_zero, sub_zero,
      norm_smul, norm_smul, norm_sphereEquatorialLift, PiLp.norm_single]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, norm_one, mul_one]; field_simp [ha.ne']; ring⟩⟩

private lemma norm_sub_southPoleStereoInv (c : ℝ) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖((southPoleStereoInv c w₁).val : EuclideanSpace ℝ (Fin 3)) -
      ((southPoleStereoInv c w₂).val : EuclideanSpace ℝ (Fin 3))‖ =
      2 / Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)) * ‖w₁ - w₂‖ := by
  have ha₁ : 0 < 1 + ‖w₁‖ ^ 2 := by positivity
  have ha₂ : 0 < 1 + ‖w₂‖ ^ 2 := by positivity
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hinner : ⟪((southPoleStereoInv c w₁).val : EuclideanSpace ℝ (Fin 3)),
      ((southPoleStereoInv c w₂).val : EuclideanSpace ℝ (Fin 3))⟫ =
      ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2))⁻¹ * (4 * ⟪w₁, w₂⟫ + (1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2)) := by
    change ⟪(1 + ‖w₁‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift w₁ -
          (1 - ‖w₁‖ ^ 2) • EuclideanSpace.single (Fin.last 2) 1),
      (1 + ‖w₂‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift w₂ -
          (1 - ‖w₂‖ ^ 2) • EuclideanSpace.single (Fin.last 2) 1)⟫ = _
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sphereEquatorialLift, inner_lift_single_last, inner_single_last_lift,
      real_inner_self_eq_norm_sq, PiLp.norm_single, RCLike.conj_to_real, norm_one, one_pow,
      mul_one, mul_zero, sub_zero, zero_sub]
    field_simp [ha₁.ne', ha₂.ne']; ring
  rw [@norm_sub_sq_real, (southPoleStereoInv c w₁).norm_val, (southPoleStereoInv c w₂).norm_val,
    hinner, mul_pow, div_pow, Real.sq_sqrt (mul_pos ha₁ ha₂).le, @norm_sub_sq_real]
  field_simp [ha₁.ne', ha₂.ne']; ring

private lemma euclideanHausdorffMeasure_southPoleStereoInv_image {c : ℝ} (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    μHE[2] (southPoleStereoInv c '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (Real.sqrt c * (1 + ‖w‖ ^ 2))) ^ 2) ∂μHE[2] := by
  let E := EuclideanSpace ℝ (Fin 2); let F := EuclideanSpace ℝ (Fin 3)
  have hk := Real.sqrt_pos.mpr hc
  rw [← euclideanHausdorffMeasure_sphereSpace_eq hc 2 (southPoleStereoInv c '' S), ← image_comp]
  set φ : E → Metric.sphere (0 : F) (1 / Real.sqrt c) :=
    SphereSpace.toScaledSphere hc ∘ southPoleStereoInv c
  have hdist : ∀ w₁ w₂ : E, dist (φ w₁) (φ w₂) =
      (2 / (Real.sqrt c * Real.sqrt ((1 + ‖w₁‖ ^ 2) * (1 + ‖w₂‖ ^ 2)))) * dist w₁ w₂ := by
    intro w₁ w₂; rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; dsimp only [φ, comp_apply]
    rw [SphereSpace.coe_toScaledSphere_apply, SphereSpace.coe_toScaledSphere_apply,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_southPoleStereoInv]
    ring
  have hφ_inj : InjOn φ S := fun w₁ _ w₂ _ h ↦ by
    have h0 : dist (φ w₁) (φ w₂) = 0 := by rw [h, dist_self]
    rw [hdist] at h0; exact dist_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (by positivity))
  have hφ_cont : ContinuousOn φ S :=
    (SphereSpace.toScaledSphere hc).continuous.comp_continuousOn (continuousOn_mk_sphereSpace ((((
      (continuous_const.add (continuous_norm.pow 2)).inv₀ fun w ↦
        (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne').smul
      ((continuous_sphereEquatorialLift.const_smul (2 : ℝ)).sub
        ((continuous_const.sub (continuous_norm.pow 2)).smul continuous_const)))).continuousOn))
  set lam : E → ℝ := fun w ↦ 2 / (Real.sqrt c * (1 + ‖w‖ ^ 2))
  have hlam_cont : ContinuousOn lam S :=
    (continuous_const.div (continuous_const.mul (continuous_const.add (continuous_norm.pow 2)))
      (fun w ↦ (mul_pos hk (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2)).ne')).continuousOn
  refine euclideanHausdorffMeasure_conformal_eq_lintegral 2 hS hφ_inj hφ_cont hlam_cont
    (fun _ _ ↦ by positivity) fun ε hε p _ ↦ ?_
  have hpair : ContinuousAt (fun q : E × E ↦
      2 / (Real.sqrt c * Real.sqrt ((1 + ‖q.1‖ ^ 2) * (1 + ‖q.2‖ ^ 2)))) (p, p) :=
    continuousAt_const.div (continuousAt_const.mul (ContinuousAt.sqrt
      ((continuous_const.add ((continuous_norm.comp continuous_fst).pow 2)).mul
        (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2))).continuousAt))
      (mul_pos hk (Real.sqrt_pos.mpr (by positivity))).ne'
  obtain ⟨δ, hδ, hspec⟩ := Metric.continuousAt_iff.mp hpair ε hε
  refine ⟨δ, hδ, fun x hx y hy ↦ ?_⟩
  have hlt := hspec (show dist (x, y) (p, p) < δ by
    rw [Prod.dist_eq, max_lt_iff]; exact ⟨mem_ball.mp hx.2, mem_ball.mp hy.2⟩)
  rw [show 2 / (Real.sqrt c * Real.sqrt ((1 + ‖p‖ ^ 2) * (1 + ‖p‖ ^ 2))) = lam p by
      rw [← sq, Real.sqrt_sq (by positivity)], Real.dist_eq, abs_lt] at hlt; rw [hdist x y]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) dist_nonneg,
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg⟩

private lemma sphereLambert_eq_southPoleStereoInv_comp {c : ℝ} (hc : 0 < c)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 2 / Real.sqrt c) :
    sphereLambert c u = southPoleStereoInv c (radialDiscMap (Real.sqrt c / 2) (c / 4) u) := by
  have hs := Real.sqrt_pos.mpr hc; have hsq := mul_norm_sq_lt_four hc hu
  have h1c : 0 < 1 - c / 4 * ‖u‖ ^ 2 := by linarith
  set s := Real.sqrt (1 - c / 4 * ‖u‖ ^ 2); have hsr : 0 < s := Real.sqrt_pos.mpr h1c
  have hs2 : s ^ 2 = 1 - c / 4 * ‖u‖ ^ 2 := Real.sq_sqrt h1c.le
  set w := radialDiscMap (Real.sqrt c / 2) (c / 4) u
  have hnw : ‖w‖ ^ 2 = (1 - s ^ 2) / s ^ 2 := by
    dsimp only [w, radialDiscMap]
    rw [norm_smul, Real.norm_of_nonneg (div_pos (by positivity) hsr).le, mul_pow, div_pow, div_pow,
      Real.sq_sqrt hc.le, Real.sq_sqrt h1c.le]; field_simp [hsr.ne']; linarith [hs2]
  have h1w : 1 + ‖w‖ ^ 2 = 1 / s ^ 2 := by rw [hnw]; field_simp [hsr.ne']; ring
  have hmw : 1 - ‖w‖ ^ 2 = (2 * s ^ 2 - 1) / s ^ 2 := by rw [hnw]; field_simp [hsr.ne']; ring
  have hc1 : (1 / s ^ 2)⁻¹ * 2 * (Real.sqrt c / 2 / s) =
      Real.sqrt c * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4) := by
    rw [show 1 - c * ‖u‖ ^ 2 / 4 = 1 - c / 4 * ‖u‖ ^ 2 by ring]
    change (1 / s ^ 2)⁻¹ * 2 * (Real.sqrt c / 2 / s) = Real.sqrt c * s; field_simp [hsr.ne']
  have hc2 : (1 / s ^ 2)⁻¹ * ((2 * s ^ 2 - 1) / s ^ 2) = -(c * ‖u‖ ^ 2 / 2 - 1) := by
    field_simp [hsr.ne']; linarith [hs2]
  apply SphereSpace.ext; apply Subtype.ext; rw [coe_val_sphereLambert hc hu]
  change _ = (1 + ‖w‖ ^ 2)⁻¹ • ((2 : ℝ) • sphereEquatorialLift w -
    (1 - ‖w‖ ^ 2) • EuclideanSpace.single (Fin.last 2) 1)
  rw [h1w, hmw, show w = (Real.sqrt c / 2 / s) • u from rfl, lift_smul, lift_smul, smul_sub,
    smul_smul, smul_smul, smul_smul, hc1, hc2, neg_smul, sub_neg_eq_add]

/-- **Spherical Lambert area preservation (compact case)**: for `0 < c` and every compact
`S ⊆ Metric.ball 0 (2 / √c)`, `μHE[2] (sphereLambert c '' S) = μHE[2] S`. -/
theorem euclideanHausdorffMeasure_sphereLambert_image_of_isCompact {c : ℝ} (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S)
    (hS_sub : S ⊆ Metric.ball 0 (2 / Real.sqrt c)) :
    μHE[2] (sphereLambert c '' S) = μHE[2] S := by
  have hs := Real.sqrt_pos.mpr hc
  have hdisc : ∀ u ∈ S, 0 < 1 - (c / 4) * ‖u‖ ^ 2 := fun u hu ↦ by
    linarith [mul_norm_sq_lt_four hc (mem_ball_zero_iff.mp (hS_sub hu))]
  set Ψ := radialDiscMap (Real.sqrt c / 2) (c / 4)
  have hΨ_cont : ContinuousOn Ψ S := fun u hu ↦
    ((hasFDerivAt_radialDiscMap _ _ (hdisc u hu)).continuousAt).continuousWithinAt
  have himg : sphereLambert c '' S = southPoleStereoInv c '' (Ψ '' S) := by
    ext x; exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨Ψ u, mem_image_of_mem _ hu,
      h ▸ (sphereLambert_eq_southPoleStereoInv_comp hc (mem_ball_zero_iff.mp (hS_sub hu))).symm⟩,
      fun ⟨_, ⟨u, hu, h₁⟩, h₂⟩ ↦ ⟨u, hu, h₂ ▸ h₁ ▸
        sphereLambert_eq_southPoleStereoInv_comp hc (mem_ball_zero_iff.mp (hS_sub hu))⟩⟩
  rw [himg, euclideanHausdorffMeasure_southPoleStereoInv_image hc
    (hS.image_of_continuousOn hΨ_cont)]
  refine lintegral_radialDiscMap_cancel (by positivity) hS hdisc fun u hu ↦ ?_
  have hdu := hdisc u hu; have h4ne : 4 - c * ‖u‖ ^ 2 ≠ 0 := by linarith
  have h1w : 1 + ‖Ψ u‖ ^ 2 = 1 / (1 - (c / 4) * ‖u‖ ^ 2) := by
    dsimp only [Ψ, radialDiscMap]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, div_pow,
      Real.sq_sqrt hc.le, Real.sq_sqrt hdu.le]; field_simp [hdu.ne', h4ne]; ring
  rw [h1w]; congr 1; field_simp [hs.ne', hdu.ne', h4ne]

/-- **Spherical Lambert area preservation (all measurable subsets)**: for `0 < c` and every
measurable set `S ⊆ Metric.ball 0 (2 / √c)`, `μHE[2] (sphereLambert c '' S) = μHE[2] S`. -/
theorem euclideanHausdorffMeasure_sphereLambert_image {c : ℝ} (hc : 0 < c)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hS_sub : S ⊆ Metric.ball 0 (2 / Real.sqrt c)) :
    μHE[2] (sphereLambert c '' S) = μHE[2] S := by
  have hs := Real.sqrt_pos.mpr hc
  let R : ℕ → ℝ := fun k ↦ (2 / Real.sqrt c) * ((k : ℝ) / ((k : ℝ) + 1))
  have hR_lt : ∀ k : ℕ, R k < 2 / Real.sqrt c := fun k ↦ mul_lt_of_lt_one_right
    (div_pos two_pos hs) ((div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith))
  have hR_mono : Monotone R := fun j k hjk ↦ mul_le_mul_of_nonneg_left (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hjk' : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk; nlinarith) (div_nonneg zero_le_two hs.le)
  have hball_eq : Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / Real.sqrt c) =
      ⋃ k : ℕ, Metric.closedBall 0 (R k) := by
    ext u; simp only [mem_ball_zero_iff, mem_iUnion, mem_closedBall_zero_iff]; constructor
    · intro hu
      have hden : 0 < 1 - ‖u‖ * Real.sqrt c / 2 :=
        sub_pos.mpr (by have := (lt_div_iff₀ hs).mp hu; linarith)
      obtain ⟨k, hk⟩ := exists_nat_gt (‖u‖ * Real.sqrt c / 2 / (1 - ‖u‖ * Real.sqrt c / 2))
      have h1 : ‖u‖ * Real.sqrt c / 2 < ((k + 1 : ℕ) : ℝ) * (1 - ‖u‖ * Real.sqrt c / 2) :=
        (div_lt_iff₀ hden).mp (hk.trans (by push_cast; linarith))
      have h4 : ‖u‖ * Real.sqrt c / 2 ≤ ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      refine ⟨k + 1, ?_⟩
      calc ‖u‖ = (2 / Real.sqrt c) * (‖u‖ * Real.sqrt c / 2) := by field_simp [hs.ne']
        _ ≤ R (k + 1) := mul_le_mul_of_nonneg_left h4 (div_nonneg zero_le_two hs.le)
    · rintro ⟨k, hk⟩; exact hk.trans_lt (hR_lt k)
  refine measure_image_exhaustion (measurable_sphereLambertInv c)
    (fun k ↦ Metric.closedBall 0 (R k)) (fun _ _ h ↦ closedBall_subset_closedBall (hR_mono h))
    (fun k ↦ isCompact_closedBall 0 (R k)) hS (hS_sub.trans_eq hball_eq)
    (fun k u hu ↦ sphereLambertInv_sphereLambert hc
      ((mem_closedBall_zero_iff.mp hu).trans_lt (hR_lt k)))
    (fun k K hKc hKB ↦ euclideanHausdorffMeasure_sphereLambert_image_of_isCompact hc hKc
      (hKB.trans fun u hu ↦ mem_ball_zero_iff.mpr
        ((mem_closedBall_zero_iff.mp hu).trans_lt (hR_lt k))))

/-- Pushforward of planar Lebesgue measure restricted to `Metric.ball 0 (2 / √c)` under
`sphereLambert c` equals `μHE[2]` on `SphereSpace 2 c` (`0 < c`). -/
theorem map_volume_restrict_sphereLambert {c : ℝ} (hc : 0 < c) :
    Measure.map (sphereLambert c)
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (Metric.ball 0 (2 / Real.sqrt c))) =
      (μHE[2] : Measure (SphereSpace 2 c)) := by
  ext A hA
  set D := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 / Real.sqrt c)
  set S := D ∩ sphereLambert c ⁻¹' A
  have hS_meas : MeasurableSet S :=
    measurableSet_ball.inter (hA.preimage (measurable_sphereLambert c))
  have himg : sphereLambert c '' S = A \ {SphereSpace.northPole} := by
    ext x; constructor
    · rintro ⟨u, ⟨huD, huA⟩, rfl⟩
      exact ⟨huA, sphereLambert_ne_northPole hc (mem_ball_zero_iff.mp huD)⟩
    · rintro ⟨hxA, hxne⟩
      refine ⟨sphereLambertInv c x, ⟨mem_ball_zero_iff.mpr (norm_sphereLambertInv_lt hc x), ?_⟩,
        sphereLambert_sphereLambertInv hc hxne⟩
      rwa [mem_preimage, sphereLambert_sphereLambertInv hc hxne]
  have hA_eq : (μHE[2] : Measure (SphereSpace 2 c)) (A \ {SphereSpace.northPole}) =
      (μHE[2] : Measure (SphereSpace 2 c)) A := by
    have hsplit := measure_inter_add_sdiff A (measurableSet_singleton SphereSpace.northPole)
      (μ := (μHE[2] : Measure (SphereSpace 2 c)))
    have hnull : (μHE[2] : Measure (SphereSpace 2 c)) (A ∩ {SphereSpace.northPole}) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans_eq
        (euclideanHausdorffMeasure_singleton_sphere _)) bot_le
    rw [hnull, zero_add] at hsplit; exact hsplit
  rw [Measure.map_apply (measurable_sphereLambert c) hA, Measure.restrict_apply
    (hA.preimage (measurable_sphereLambert c)), inter_comm _ D, ← volume_eq_muHE2,
    ← euclideanHausdorffMeasure_sphereLambert_image hc hS_meas inter_subset_left, himg, hA_eq]

/-! ### Section 3: Hyperbolic Lambert Azimuthal Projection (`c < 0`) -/

private lemma hyperbolicLambert_mem_hyperboloid {c : ℝ} (hc : c < 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    (1 - c * ‖u‖ ^ 2 / 2,
      (Real.sqrt (-c) * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) ∈
      TauCeti.hyperboloid (EuclideanSpace ℝ (Fin 2)) := by
  have h1c : 0 ≤ 1 - c * ‖u‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖u‖]
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def]
  refine ⟨by nlinarith [sq_nonneg ‖u‖], ?_⟩; dsimp only
  rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    mul_pow, mul_pow, Real.sq_sqrt (neg_pos.mpr hc).le, Real.sq_sqrt h1c]
  ring

/-- Global hyperbolic Lambert azimuthal equal-area projection
`EuclideanSpace ℝ (Fin 2) → HyperbolicSpace 2 c` for `c < 0`, sending `u` to the point with
hyperboloid coordinates `(1 - c‖u‖²/2, √(-c)√(1 - c‖u‖²/4) • u)` (time first) and totalized to
`HyperbolicSpace.origin` for `0 ≤ c`. -/
def hyperbolicLambert (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : HyperbolicSpace 2 c :=
  if hc : c < 0 then
    ⟨HyperboloidSpace.ofHyperboloid
      ⟨(1 - c * ‖u‖ ^ 2 / 2, (Real.sqrt (-c) * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u),
        hyperbolicLambert_mem_hyperboloid hc u⟩⟩
  else HyperbolicSpace.origin

/-- Definitional hyperboloid coordinate formula for `SpaceForm.hyperbolicLambert`. -/
theorem hyperbolicLambert_def (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ((hyperbolicLambert c u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      if c < 0 then
        (1 - c * ‖u‖ ^ 2 / 2, (Real.sqrt (-c) * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u)
      else (1, 0) := by
  dsimp only [hyperbolicLambert]; split_ifs
  · simp [HyperbolicSpace.toHyperboloid_def]
  · exact HyperbolicSpace.coe_toHyperboloid_origin

/-- Explicit hyperboloid coordinates `(t, x)` of `hyperbolicLambert c u` for `c < 0`. -/
theorem coe_toHyperboloid_hyperbolicLambert {c : ℝ} (hc : c < 0) (u : EuclideanSpace ℝ (Fin 2)) :
    ((hyperbolicLambert c u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (1 - c * ‖u‖ ^ 2 / 2, (Real.sqrt (-c) * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u) := by
  rw [hyperbolicLambert_def, ite_eq_left hc]

@[simp, grind =] theorem hyperbolicLambert_zero (c : ℝ) :
    hyperbolicLambert c 0 = HyperbolicSpace.origin := by
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    hyperbolicLambert_def, HyperbolicSpace.coe_toHyperboloid_origin]; split_ifs <;> simp

/-- Global inverse hyperbolic Lambert projection `HyperbolicSpace 2 c → EuclideanSpace ℝ (Fin 2)`,
mapping `(t, x) = p.toHyperboloid` to `√(2 / ((-c) * (t + 1))) • x` for `c < 0` (and `0` for
`0 ≤ c`). -/
def hyperbolicLambertInv (c : ℝ) (p : HyperbolicSpace 2 c) : EuclideanSpace ℝ (Fin 2) :=
  if c < 0 then
    let t := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1
    let x := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2
    Real.sqrt (2 / ((-c) * (t + 1))) • x
  else 0

/-- Definitional unfolding of `SpaceForm.hyperbolicLambertInv`. -/
theorem hyperbolicLambertInv_def (c : ℝ) (p : HyperbolicSpace 2 c) :
    hyperbolicLambertInv c p =
      if c < 0 then
        let t := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1
        let x := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2
        Real.sqrt (2 / ((-c) * (t + 1))) • x
      else 0 := by rfl

@[simp, grind =] theorem hyperbolicLambertInv_origin (c : ℝ) :
    hyperbolicLambertInv c HyperbolicSpace.origin = 0 := by
  rw [hyperbolicLambertInv_def, HyperbolicSpace.coe_toHyperboloid_origin]; split_ifs <;> simp

/-- Left-inverse identity `hyperbolicLambertInv c (hyperbolicLambert c u) = u` for `c < 0`. -/
theorem hyperbolicLambertInv_hyperbolicLambert {c : ℝ} (hc : c < 0) (u : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicLambertInv c (hyperbolicLambert c u) = u := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h1c : 0 < 1 - c * ‖u‖ ^ 2 / 4 := by nlinarith [sq_nonneg ‖u‖]
  set r := Real.sqrt (1 - c * ‖u‖ ^ 2 / 4); have hr : 0 < r := Real.sqrt_pos.mpr h1c
  rw [hyperbolicLambertInv_def, ite_eq_left hc, coe_toHyperboloid_hyperbolicLambert hc u, smul_smul]
  have ht1 : (1 - c * ‖u‖ ^ 2 / 2) + 1 = 2 * r ^ 2 := by
    dsimp only [r]; rw [Real.sq_sqrt h1c.le]; ring
  rw [ht1, show 2 / ((-c) * (2 * r ^ 2)) = (Real.sqrt (-c) * r)⁻¹ ^ 2 by
    rw [inv_pow, mul_pow, Real.sq_sqrt (neg_pos.mpr hc).le]; field_simp [hc.ne', hr.ne'],
    Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hs.le hr.le)),
    inv_mul_cancel₀ (mul_pos hs hr).ne', one_smul]

/-- Right-inverse identity `hyperbolicLambert c (hyperbolicLambertInv c p) = p` for `c < 0`. -/
theorem hyperbolicLambert_hyperbolicLambertInv {c : ℝ} (hc : c < 0) (p : HyperbolicSpace 2 c) :
    hyperbolicLambert c (hyperbolicLambertInv c p) = p := by
  set t := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1
  set x := (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2
  have ht0 : 0 < t := by
    dsimp only [t]; rw [HyperbolicSpace.toHyperboloid_def]; exact p.val.time_pos
  have htsq : t ^ 2 = 1 + ‖x‖ ^ 2 := by
    dsimp only [t, x]; rw [HyperbolicSpace.toHyperboloid_def]; exact p.val.time_sq
  have ht_ge : 1 ≤ t := (sq_le_sq₀ zero_le_one ht0.le).mp (by nlinarith [sq_nonneg ‖x‖])
  have ht1 : 0 < t + 1 := by linarith
  have hneg : 0 < -c := neg_pos.mpr hc
  have hu_eq : hyperbolicLambertInv c p = Real.sqrt (2 / ((-c) * (t + 1))) • x := by
    rw [hyperbolicLambertInv_def, ite_eq_left hc]
  have hnu : ‖hyperbolicLambertInv c p‖ ^ 2 = 2 * (t - 1) / (-c) := by
    rw [hu_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg zero_le_two (mul_pos hneg ht1).le),
      show ‖x‖ ^ 2 = (t - 1) * (t + 1) by linarith]; field_simp [hneg.ne', ht1.ne']
  have hcancel : c * (2 * (t - 1) / (-c)) = -2 * (t - 1) := by
    rw [div_neg, mul_neg, mul_div_cancel₀ _ hc.ne]; ring
  have hfst : 1 - c * ‖hyperbolicLambertInv c p‖ ^ 2 / 2 = t := by rw [hnu, hcancel]; ring
  have hrad : 1 - c * ‖hyperbolicLambertInv c p‖ ^ 2 / 4 = (t + 1) / 2 := by rw [hnu, hcancel]; ring
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    coe_toHyperboloid_hyperbolicLambert hc, hfst, hrad, hu_eq, smul_smul]
  have hfac : Real.sqrt (-c) * Real.sqrt ((t + 1) / 2) * Real.sqrt (2 / ((-c) * (t + 1))) = 1 := by
    rw [← Real.sqrt_mul hneg.le, ← Real.sqrt_mul (mul_nonneg hneg.le (by positivity)),
      show (-c) * ((t + 1) / 2) * (2 / ((-c) * (t + 1))) = 1 by
        field_simp [hc.ne, hneg.ne', ht1.ne'], Real.sqrt_one]
  rw [hfac, one_smul]

/-- Continuity of `hyperbolicLambert c` for `c < 0`. -/
theorem continuous_hyperbolicLambert {c : ℝ} (hc : c < 0) :
    Continuous (hyperbolicLambert c) := by
  have hcomp : Continuous (HyperbolicSpace.homeomorphEuclidean 2 c ∘ hyperbolicLambert c) := by
    have heq : HyperbolicSpace.homeomorphEuclidean 2 c ∘ hyperbolicLambert c =
        fun u : EuclideanSpace ℝ (Fin 2) ↦
          (Real.sqrt (-c) * Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) • u := funext fun u ↦ by
      rw [comp_apply, HyperbolicSpace.homeomorphEuclidean_apply,
        coe_toHyperboloid_hyperbolicLambert hc]
    rw [heq]; fun_prop
  exact ((HyperbolicSpace.homeomorphEuclidean 2 c).symm.continuous.comp hcomp).congr
    fun u ↦ (HyperbolicSpace.homeomorphEuclidean 2 c).symm_apply_apply _

/-- Continuity of `hyperbolicLambertInv c` for `c < 0`. -/
theorem continuous_hyperbolicLambertInv {c : ℝ} (hc : c < 0) :
    Continuous (hyperbolicLambertInv c) := by
  rw [show hyperbolicLambertInv c = fun p : HyperbolicSpace 2 c ↦
      Real.sqrt (2 / ((-c) * ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 + 1))) •
        (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2 from
    funext fun p ↦ by rw [hyperbolicLambertInv_def, ite_eq_left hc]]
  have hc_to := HyperbolicSpace.continuous_coe_toHyperboloid 2 c
  refine (Real.continuous_sqrt.comp (continuous_const.div (continuous_const.mul
    ((continuous_fst.comp hc_to).add continuous_const)) fun p ↦ ?_)).smul
    (continuous_snd.comp hc_to)
  have ht0 : 0 < (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 := by
    rw [HyperbolicSpace.toHyperboloid_def]; exact p.val.time_pos
  change (-c) * ((p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 + 1) ≠ 0
  exact (mul_pos (neg_pos.mpr hc) (by linarith)).ne'

/-- Global homeomorphism `EuclideanSpace ℝ (Fin 2) ≃ₜ HyperbolicSpace 2 c` for `c < 0` given by
the hyperbolic Lambert equal-area projection. -/
def hyperbolicLambertEquiv {c : ℝ} (hc : c < 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ HyperbolicSpace 2 c where
  toFun := hyperbolicLambert c
  invFun := hyperbolicLambertInv c
  left_inv := hyperbolicLambertInv_hyperbolicLambert hc
  right_inv := hyperbolicLambert_hyperbolicLambertInv hc
  continuous_toFun := continuous_hyperbolicLambert hc
  continuous_invFun := continuous_hyperbolicLambertInv hc

@[simp, grind =] theorem hyperbolicLambertEquiv_apply {c : ℝ} (hc : c < 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicLambertEquiv hc u = hyperbolicLambert c u := by rfl

@[simp, grind =] theorem hyperbolicLambertEquiv_symm_apply {c : ℝ} (hc : c < 0)
    (p : HyperbolicSpace 2 c) :
    (hyperbolicLambertEquiv hc).symm p = hyperbolicLambertInv c p := by rfl

/-- Global Borel measurability of `hyperbolicLambert c` for all `c : ℝ`. -/
theorem measurable_hyperbolicLambert (c : ℝ) : Measurable (hyperbolicLambert c) := by
  by_cases hc : c < 0
  · exact (continuous_hyperbolicLambert hc).measurable
  · rw [show hyperbolicLambert c = fun _ ↦ HyperbolicSpace.origin from funext fun u ↦ by
      dsimp only [hyperbolicLambert]; rw [dite_eq_right hc]]; exact measurable_const

/-- Global Borel measurability of `hyperbolicLambertInv c` for all `c : ℝ`. -/
theorem measurable_hyperbolicLambertInv (c : ℝ) : Measurable (hyperbolicLambertInv c) := by
  by_cases hc : c < 0
  · exact (continuous_hyperbolicLambertInv hc).measurable
  · rw [show hyperbolicLambertInv c = fun _ ↦ 0 from funext fun p ↦ by
      rw [hyperbolicLambertInv_def, ite_eq_right hc]]; exact measurable_const

/-- Exact geodesic distance from `HyperbolicSpace.origin` under `hyperbolicLambert` (`arsinh`
form): `dist origin (hyperbolicLambert c u) = (2 / √(-c)) * arsinh(√(-c) * ‖u‖ / 2)`. -/
theorem dist_origin_hyperbolicLambert {c : ℝ} (hc : c < 0) (u : EuclideanSpace ℝ (Fin 2)) :
    dist HyperbolicSpace.origin (hyperbolicLambert c u) =
      (2 / Real.sqrt (-c)) * Real.arsinh (Real.sqrt (-c) * ‖u‖ / 2) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc
    (HyperbolicSpace.origin : HyperbolicSpace 2 c) (hyperbolicLambert c u)
  rw [HyperbolicSpace.coe_toHyperboloid_origin, coe_toHyperboloid_hyperbolicLambert hc,
    TauCeti.lorentzForm_apply, inner_zero_left] at hcosh
  dsimp only at hcosh; simp only [one_mul, zero_sub, neg_neg] at hcosh
  set s := Real.arsinh (Real.sqrt (-c) * ‖u‖ / 2)
  have hs_nn : 0 ≤ s := Real.arsinh_nonneg_iff.mpr (by positivity)
  have hcosh2 : Real.cosh (2 * s) = 1 - c * ‖u‖ ^ 2 / 2 := by
    rw [Real.cosh_two_mul,
      show Real.cosh s ^ 2 = 1 + Real.sinh s ^ 2 by linarith [Real.cosh_sq_sub_sinh_sq s],
      Real.sinh_arsinh, div_pow, mul_pow, Real.sq_sqrt (neg_pos.mpr hc).le]; ring
  have heq := congrArg Real.arcosh (hcosh.trans hcosh2.symm)
  rw [Real.arcosh_cosh (mul_nonneg hs.le dist_nonneg),
    Real.arcosh_cosh (mul_nonneg zero_le_two hs_nn)] at heq
  calc dist HyperbolicSpace.origin (hyperbolicLambert c u)
      = (2 * s) / Real.sqrt (-c) := (eq_div_iff_mul_eq hs.ne').mpr (by linarith)
    _ = (2 / Real.sqrt (-c)) * s := by ring

/-- Exact geodesic distance from `HyperbolicSpace.origin` under `hyperbolicLambert` (`arcosh`
form): `dist origin (hyperbolicLambert c u) = arcosh(1 - c * ‖u‖² / 2) / √(-c)`. -/
theorem dist_origin_hyperbolicLambert_eq_arcosh {c : ℝ} (hc : c < 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    dist HyperbolicSpace.origin (hyperbolicLambert c u) =
      Real.arcosh (1 - c * ‖u‖ ^ 2 / 2) / Real.sqrt (-c) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hcosh := HyperbolicSpace.cosh_sqrt_neg_mul_dist hc
    (HyperbolicSpace.origin : HyperbolicSpace 2 c) (hyperbolicLambert c u)
  rw [HyperbolicSpace.coe_toHyperboloid_origin, coe_toHyperboloid_hyperbolicLambert hc,
    TauCeti.lorentzForm_apply, inner_zero_left] at hcosh
  dsimp only at hcosh; simp only [one_mul, zero_sub, neg_neg] at hcosh
  rw [← hcosh, Real.arcosh_cosh (mul_nonneg hs.le dist_nonneg), mul_div_cancel_left₀ _ hs.ne']

/-- `O(2)`-equivariance of `hyperbolicLambert c`: every spatial linear isometry commutes with
`hyperbolicLambert c`. -/
theorem hyperbolicLambert_ofSpatialIsometry (c : ℝ)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2)) :
    HyperbolicSpace.ofSpatialIsometry e (hyperbolicLambert c u) = hyperbolicLambert c (e u) := by
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    HyperbolicSpace.coe_toHyperboloid_ofSpatialIsometry, hyperbolicLambert_def,
    hyperbolicLambert_def, e.norm_map]
  split_ifs
  · exact Prod.ext rfl (map_smul e _ u)
  · simp

/-! ### Section 4: Exact Hyperbolic Area Preservation (`c < 0`) -/

private def hyperbPoincareInv (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : HyperbolicSpace 2 c :=
  if hw : ‖w‖ < 1 then
    ⟨hyperboloidToPoincare.symm
      (Metric.PoincareBall.ofBall ⟨w, mem_ball_zero_iff.mpr hw⟩)⟩
  else HyperbolicSpace.origin

private lemma dist_hyperbPoincareInv {c : ℝ} (hc : c < 0)
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2)} (h₁ : ‖w₁‖ < 1) (h₂ : ‖w₂‖ < 1) :
    dist (hyperbPoincareInv c w₁) (hyperbPoincareInv c w₂) =
      2 * Real.arsinh (dist w₁ w₂ / Real.sqrt ((1 - ‖w₁‖ ^ 2) * (1 - ‖w₂‖ ^ 2))) /
        Real.sqrt (-c) := by
  rw [HyperbolicSpace.dist_eq_of_neg hc]; simp only [hyperbPoincareInv, h₁, h₂, ↓reduceDIte]
  set u₁ := Metric.PoincareBall.ofBall ⟨w₁, mem_ball_zero_iff.mpr h₁⟩
  set u₂ := Metric.PoincareBall.ofBall ⟨w₂, mem_ball_zero_iff.mpr h₂⟩
  have hd : dist (hyperboloidToPoincare.symm u₁)
      (hyperboloidToPoincare.symm u₂) = 2 * dist u₁ u₂ := by
    simpa only [Equiv.apply_symm_apply] using dist_hyperboloidToPoincare
      (hyperboloidToPoincare.symm u₁) (hyperboloidToPoincare.symm u₂)
  rw [hd, Metric.PoincareBall.dist_eq]; rfl

private lemma tendsto_arsinh_div_zero_right :
    Tendsto (fun z : ℝ ↦ Real.arsinh z / z) (𝓝[>] 0) (𝓝 1) := by
  refine ((hasDerivAt_iff_tendsto_slope.mp (by simpa using Real.hasDerivAt_arsinh 0)).mono_left
    (nhdsWithin_mono 0 fun _ hz ↦ ne_of_gt hz)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z (_ : 0 < z)
  simp [slope, Real.arsinh_zero, div_eq_inv_mul]

private lemma hyperbPoincareInv_local_conformal {c : ℝ} (hc : c < 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_ball : S ⊆ Metric.ball 0 1) {ε : ℝ} (hε : 0 < ε)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    ∃ δ > 0, ∀ x ∈ S ∩ Metric.ball p δ, ∀ y ∈ S ∩ Metric.ball p δ,
      (2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2)) - ε) * dist x y ≤
        dist (hyperbPoincareInv c x) (hyperbPoincareInv c y) ∧
      dist (hyperbPoincareInv c x) (hyperbPoincareInv c y) ≤
        (2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2)) + ε) * dist x y := by
  have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have h1p : 0 < 1 - ‖p‖ ^ 2 := h1m p hp
  let lp := 2 / (Real.sqrt (-c) * (1 - ‖p‖ ^ 2)); let η := ε / (2 * (lp + ε / 2))
  have hden_p : 0 < lp + ε / 2 := add_pos (div_pos zero_lt_two (mul_pos hk h1p)) (half_pos hε)
  have hη_pos : 0 < η := div_pos hε (by linarith)
  obtain ⟨δ₂, hδ₂, ha_spec⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp tendsto_arsinh_div_zero_right) η hη_pos
  let d : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun q ↦ Real.sqrt ((1 - ‖q.1‖ ^ 2) * (1 - ‖q.2‖ ^ 2))
  have hd_pp : d (p, p) = 1 - ‖p‖ ^ 2 := by dsimp only [d]; rw [← sq, Real.sqrt_sq h1p.le]
  have hd_c : ContinuousAt d (p, p) := (((continuous_const.sub ((continuous_norm.comp
    continuous_fst).pow 2)).mul (continuous_const.sub ((continuous_norm.comp
    continuous_snd).pow 2))).sqrt).continuousAt
  obtain ⟨δ₁, hδ₁, hG_spec⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun q ↦ 2 / (Real.sqrt (-c) * d q)) (p, p) from continuousAt_const.div
      (continuousAt_const.mul hd_c) (by rw [hd_pp]; exact (mul_pos hk h1p).ne'))
    (ε / 2) (half_pos hε)
  obtain ⟨δ₃, hδ₃, hz_spec⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun q ↦ dist q.1 q.2 / d q) (p, p) from
      (continuous_fst.dist continuous_snd).continuousAt.div hd_c (by rw [hd_pp]; exact h1p.ne'))
    δ₂ hδ₂
  refine ⟨min δ₁ δ₃, lt_min hδ₁ hδ₃, fun x hx y hy ↦ ?_⟩
  have hG_bd := hG_spec (show dist (x, y) (p, p) < δ₁ by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hx.2).trans_le (min_le_left _ _),
      (mem_ball.mp hy.2).trans_le (min_le_left _ _)⟩)
  rw [show 2 / (Real.sqrt (-c) * d (p, p)) = lp by rw [hd_pp], Real.dist_eq, abs_lt] at hG_bd
  rw [dist_hyperbPoincareInv hc (mem_ball_zero_iff.mp (hS_ball hx.1))
    (mem_ball_zero_iff.mp (hS_ball hy.1))]
  by_cases hxy : x = y
  · subst hxy; simp
  · let z := dist x y / d (x, y)
    have hz_pos : 0 < z :=
      div_pos (dist_pos.mpr hxy) (Real.sqrt_pos.mpr (mul_pos (h1m x hx.1) (h1m y hy.1)))
    have hz_lt : z < δ₂ := by
      have h := hz_spec (show dist (x, y) (p, p) < δ₃ by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨(mem_ball.mp hx.2).trans_le (min_le_right _ _),
          (mem_ball.mp hy.2).trans_le (min_le_right _ _)⟩)
      simp only [dist_self, zero_div, Real.dist_eq, sub_zero] at h; rwa [abs_of_pos hz_pos] at h
    have ha_bd := ha_spec hz_pos (by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt)
    rw [Real.dist_eq, abs_lt] at ha_bd
    have ha_le : Real.arsinh z ≤ z := by
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hz_pos
        Real.continuous_sinh.continuousOn fun v _ ↦ Real.hasDerivAt_sinh v
      rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hz_pos.ne'] at hξ
      exact (Real.arsinh_le_arsinh.mpr (by nlinarith [Real.one_le_cosh ξ, hz_pos])).trans_eq
        (Real.arsinh_sinh z)
    have ha_ge : (1 - η) * z ≤ Real.arsinh z := by
      linarith [(lt_div_iff₀ hz_pos).mp (by linarith [ha_bd.1] : 1 - η < Real.arsinh z / z)]
    have hGz : 2 * z / Real.sqrt (-c) = (2 / (Real.sqrt (-c) * d (x, y))) * dist x y := by
      dsimp only [z]; ring
    have hη_mul : η * (2 / (Real.sqrt (-c) * d (x, y))) ≤ ε / 2 :=
      calc η * (2 / (Real.sqrt (-c) * d (x, y)))
          ≤ η * (lp + ε / 2) := mul_le_mul_of_nonneg_left (by linarith [hG_bd.2]) hη_pos.le
        _ = ε / 2 := by dsimp only [η]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hden_p.ne']
    change (lp - ε) * dist x y ≤ 2 * Real.arsinh z / Real.sqrt (-c) ∧
      2 * Real.arsinh z / Real.sqrt (-c) ≤ (lp + ε) * dist x y
    exact ⟨(calc (lp - ε) * dist x y
        ≤ ((1 - η) * (2 / (Real.sqrt (-c) * d (x, y)))) * dist x y :=
          mul_le_mul_of_nonneg_right (by linarith [hG_bd.1, hη_mul]) dist_nonneg
      _ = 2 * ((1 - η) * z) / Real.sqrt (-c) := by rw [← mul_assoc, mul_assoc (1 - η), ← hGz]; ring
      _ ≤ 2 * Real.arsinh z / Real.sqrt (-c) := div_le_div_of_nonneg_right (by linarith) hk.le),
      (calc 2 * Real.arsinh z / Real.sqrt (-c) ≤ 2 * z / Real.sqrt (-c) :=
          div_le_div_of_nonneg_right (by linarith) hk.le
      _ ≤ (lp + ε) * dist x y := by
          rw [hGz]; exact mul_le_mul_of_nonneg_right (by linarith [hG_bd.2]) dist_nonneg)⟩

private lemma euclideanHausdorffMeasure_hyperbPoincareInv_image {c : ℝ} (hc : c < 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) (hS_ball : S ⊆ Metric.ball 0 1) :
    μHE[2] (hyperbPoincareInv c '' S) =
      ∫⁻ w in S, ENNReal.ofReal ((2 / (Real.sqrt (-c) * (1 - ‖w‖ ^ 2))) ^ 2) ∂μHE[2] := by
  let E := EuclideanSpace ℝ (Fin 2); have hk := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have h1m : ∀ w ∈ S, 0 < 1 - ‖w‖ ^ 2 := fun w hw ↦ by
    have := mem_ball_zero_iff.mp (hS_ball hw); nlinarith [norm_nonneg w]
  have hφ_inj : InjOn (hyperbPoincareInv c) S := fun w₁ hw₁ w₂ hw₂ h ↦ by
    have h1 : ∀ w, ‖w‖ < 1 →
        (hyperboloidToPoincare (hyperbPoincareInv c w).val).1 = w :=
      fun w hw ↦ by simp [hyperbPoincareInv, hw]
    have hcon := congrArg (fun p : HyperbolicSpace 2 c ↦ (hyperboloidToPoincare p.val).1) h
    rwa [h1 w₁ (mem_ball_zero_iff.mp (hS_ball hw₁)),
      h1 w₂ (mem_ball_zero_iff.mp (hS_ball hw₂))] at hcon
  have hφ_cont : ContinuousOn (hyperbPoincareInv c) S := by
    have h1 : ContinuousOn (fun w : E ↦
        (HyperbolicSpace.homeomorphEuclidean 2 c).symm ((2 / (1 - ‖w‖ ^ 2)) • w)) S :=
      (HyperbolicSpace.homeomorphEuclidean 2 c).symm.continuous.continuousOn.comp
        ((continuousOn_const.div (continuous_const.sub
          ((continuous_norm : Continuous fun w : E ↦ ‖w‖).pow 2)).continuousOn
          fun w hw ↦ (h1m w hw).ne').smul (continuousOn_id (s := S))) (mapsTo_univ _ _)
    refine h1.congr fun w hw ↦ ?_
    have hlt := mem_ball_zero_iff.mp (hS_ball hw); have hpos := h1m w hw
    apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
    rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
      HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
    simp only [hyperbPoincareInv, hlt, ↓reduceDIte, HyperbolicSpace.toHyperboloid_def,
      val_hyperboloidToPoincare_symm, Metric.PoincareBall.toBall_ofBall]
    refine Prod.ext ?_ rfl
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two hpos.le), mul_pow, show 1 +
        (2 / (1 - ‖w‖ ^ 2)) ^ 2 * ‖w‖ ^ 2 = ((1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2)) ^ 2 by
        field_simp [hpos.ne']; ring, Real.sqrt_sq (div_nonneg (by positivity) hpos.le)]
  exact euclideanHausdorffMeasure_conformal_eq_lintegral
    (X := E) (Y := HyperbolicSpace 2 c) 2 hS hφ_inj hφ_cont
    (continuousOn_const.div (continuousOn_const.mul (continuous_const.sub
      ((continuous_norm : Continuous fun w : E ↦ ‖w‖).pow 2)).continuousOn)
      fun w hw ↦ (mul_pos hk (h1m w hw)).ne')
    (fun w hw ↦ div_pos zero_lt_two (mul_pos hk (h1m w hw)))
    fun _ hε _ hp ↦ hyperbPoincareInv_local_conformal hc hS_ball hε hp

private lemma norm_radialDiscMap_neg_lt_one {c : ℝ} (hc : c < 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖radialDiscMap (Real.sqrt (-c) / 2) (c / 4) u‖ < 1 := by
  have h1c : 1 ≤ 1 - c / 4 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  rw [radialDiscMap, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (sq_lt_sq₀ (by positivity) zero_le_one).mp ?_
  rw [one_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt (neg_pos.mpr hc).le,
    Real.sq_sqrt (by linarith), div_mul_eq_mul_div, div_lt_one (by linarith)]
  nlinarith [sq_nonneg ‖u‖]

private lemma hyperbolicLambert_eq_hyperbPoincareInv_comp {c : ℝ} (hc : c < 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    hyperbolicLambert c u = hyperbPoincareInv c (radialDiscMap (Real.sqrt (-c) / 2) (c / 4) u) := by
  have h1c : 0 < 1 - c / 4 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  set s := Real.sqrt (1 - c / 4 * ‖u‖ ^ 2); have hsr : 0 < s := Real.sqrt_pos.mpr h1c
  have hs2 : s ^ 2 = 1 - c / 4 * ‖u‖ ^ 2 := Real.sq_sqrt h1c.le
  set w := radialDiscMap (Real.sqrt (-c) / 2) (c / 4) u
  have hlt := norm_radialDiscMap_neg_lt_one hc u
  have hnw : ‖w‖ ^ 2 = (s ^ 2 - 1) / s ^ 2 := by
    change ‖(Real.sqrt (-c) / 2 / s) • u‖ ^ 2 = (s ^ 2 - 1) / s ^ 2
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, div_pow,
      Real.sq_sqrt (neg_pos.mpr hc).le]; field_simp [hsr.ne']; rw [hs2]; ring
  have hden : 1 - ‖w‖ ^ 2 = 1 / s ^ 2 := by rw [hnw]; field_simp [hsr.ne']; ring
  have hnum : 1 + ‖w‖ ^ 2 = (2 * s ^ 2 - 1) / s ^ 2 := by rw [hnw]; field_simp [hsr.ne']; ring
  apply HyperbolicSpace.ext; apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  rw [← HyperbolicSpace.toHyperboloid_def, ← HyperbolicSpace.toHyperboloid_def,
    coe_toHyperboloid_hyperbolicLambert hc]
  dsimp only [hyperbPoincareInv]; rw [dite_eq_left hlt]
  simp only [HyperbolicSpace.toHyperboloid_def, val_hyperboloidToPoincare_symm,
    Metric.PoincareBall.toBall_ofBall, hnum, hden]
  dsimp only [w, radialDiscMap]; rw [smul_smul]
  refine Prod.ext ?_ (congrArg (· • u) ?_)
  · field_simp [hsr.ne']; linarith [hs2]
  · rw [show 1 - c * ‖u‖ ^ 2 / 4 = 1 - c / 4 * ‖u‖ ^ 2 by ring]
    change Real.sqrt (-c) * s = 2 / (1 / s ^ 2) * (Real.sqrt (-c) / 2 / s)
    field_simp [hsr.ne']

/-- **Hyperbolic Lambert area preservation (compact case)**: for `c < 0` and every compact
`S : Set (EuclideanSpace ℝ (Fin 2))`, `μHE[2] (hyperbolicLambert c '' S) = μHE[2] S`. -/
theorem euclideanHausdorffMeasure_hyperbolicLambert_image_of_isCompact {c : ℝ} (hc : c < 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    μHE[2] (hyperbolicLambert c '' S) = μHE[2] S := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
  have hdisc : ∀ u ∈ S, 0 < 1 - (c / 4) * ‖u‖ ^ 2 := fun u _ ↦ by nlinarith [sq_nonneg ‖u‖]
  set Ψ := radialDiscMap (Real.sqrt (-c) / 2) (c / 4)
  have hΨ_cont : ContinuousOn Ψ S := fun u hu ↦
    ((hasFDerivAt_radialDiscMap _ _ (hdisc u hu)).continuousAt).continuousWithinAt
  have hΨ_ball : Ψ '' S ⊆ Metric.ball 0 1 := by
    rintro _ ⟨u, _, rfl⟩; exact mem_ball_zero_iff.mpr (norm_radialDiscMap_neg_lt_one hc u)
  have himg : hyperbolicLambert c '' S = hyperbPoincareInv c '' (Ψ '' S) := by
    ext p; exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨Ψ u, mem_image_of_mem _ hu,
      h ▸ (hyperbolicLambert_eq_hyperbPoincareInv_comp hc u).symm⟩,
      fun ⟨_, ⟨u, hu, h₁⟩, h₂⟩ ↦
        ⟨u, hu, h₂ ▸ h₁ ▸ hyperbolicLambert_eq_hyperbPoincareInv_comp hc u⟩⟩
  rw [himg, euclideanHausdorffMeasure_hyperbPoincareInv_image hc
    (hS.image_of_continuousOn hΨ_cont) hΨ_ball]
  refine lintegral_radialDiscMap_cancel (by positivity) hS hdisc fun u hu ↦ ?_
  have hdu := hdisc u hu; have h4ne : 4 - c * ‖u‖ ^ 2 ≠ 0 := by nlinarith [sq_nonneg ‖u‖]
  have h1w : 1 - ‖Ψ u‖ ^ 2 = 1 / (1 - (c / 4) * ‖u‖ ^ 2) := by
    dsimp only [Ψ, radialDiscMap]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, div_pow,
      Real.sq_sqrt (neg_pos.mpr hc).le, Real.sq_sqrt hdu.le]; field_simp [hdu.ne', h4ne]; ring
  rw [h1w]; congr 1; field_simp [hs.ne', hdu.ne', h4ne]

/-- **Hyperbolic Lambert area preservation (all measurable subsets)**: for `c < 0` and every
measurable set `S : Set (EuclideanSpace ℝ (Fin 2))`,
`μHE[2] (hyperbolicLambert c '' S) = μHE[2] S`. -/
theorem euclideanHausdorffMeasure_hyperbolicLambert_image {c : ℝ} (hc : c < 0)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    μHE[2] (hyperbolicLambert c '' S) = μHE[2] S :=
  measure_image_exhaustion (measurable_hyperbolicLambertInv c)
    (fun k ↦ Metric.closedBall 0 k) (fun _ _ h ↦ closedBall_subset_closedBall (Nat.cast_le.mpr h))
    (fun k ↦ isCompact_closedBall 0 k) hS
    (by rw [Metric.iUnion_closedBall_nat]; exact subset_univ S)
    (fun _ u _ ↦ hyperbolicLambertInv_hyperbolicLambert hc u)
    (fun _ K hKc _ ↦ euclideanHausdorffMeasure_hyperbolicLambert_image_of_isCompact hc hKc)

/-- Pushforward of planar Lebesgue measure under `hyperbolicLambert c` equals `μHE[2]` on
`HyperbolicSpace 2 c` (`c < 0`). -/
theorem map_volume_hyperbolicLambert {c : ℝ} (hc : c < 0) :
    Measure.map (hyperbolicLambert c) (volume : Measure (EuclideanSpace ℝ (Fin 2))) =
      (μHE[2] : Measure (HyperbolicSpace 2 c)) := by
  ext A hA; set S := hyperbolicLambert c ⁻¹' A
  have himg : hyperbolicLambert c '' S = A := by
    ext p; exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hp ↦
      ⟨hyperbolicLambertInv c p, by rwa [mem_preimage, hyperbolicLambert_hyperbolicLambertInv hc],
        hyperbolicLambert_hyperbolicLambertInv hc p⟩⟩
  have hS : MeasurableSet S := hA.preimage (measurable_hyperbolicLambert c)
  rw [Measure.map_apply (measurable_hyperbolicLambert c) hA, ← volume_eq_muHE2,
    ← euclideanHausdorffMeasure_hyperbolicLambert_image hc hS, himg]

/-! ### Section 5: Curvature $c \to 0$ Euclidean Limits and Non-Vacuity Witnesses -/

private lemma tendsto_sqrt_one_sub_zero (u : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun c : ℝ ↦ Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) (𝓝 0) (𝓝 1) := by
  have hc0 : Continuous (fun c : ℝ ↦ Real.sqrt (1 - c * ‖u‖ ^ 2 / 4)) := by fun_prop
  simpa using hc0.tendsto 0

/-- **Euclidean curvature limit (`c → 0⁺`)**: as `c → 𝓝[>] 0`, every `u : EuclideanSpace ℝ (Fin 2)`
eventually lies inside `Metric.ball 0 (2 / √c)`, the spatial projection of `toScaledSphere hc
(sphereLambert c u)` converges to `u`, and its vertical offset `+ 1 / √c` converges to `0`. -/
theorem tendsto_toScaledSphere_sphereLambert (u : EuclideanSpace ℝ (Fin 2)) :
    (∀ᶠ c in 𝓝[>] (0 : ℝ), ‖u‖ < 2 / Real.sqrt c) ∧
    Tendsto (fun c : ℝ ↦ if hc : 0 < c then
        WithLp.toLp 2 (fun i : Fin 2 ↦
          ((SphereSpace.toScaledSphere hc (sphereLambert c u) :
            EuclideanSpace ℝ (Fin 3)) i.castSucc))
      else 0) (𝓝[>] 0) (𝓝 u) ∧
    Tendsto (fun c : ℝ ↦ if hc : 0 < c then
        (SphereSpace.toScaledSphere hc (sphereLambert c u) :
          EuclideanSpace ℝ (Fin 3)) (Fin.last 2) + 1 / Real.sqrt c
      else 0) (𝓝[>] 0) (𝓝 0) := by
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).trans (by rw [Real.sqrt_zero]),
      eventually_nhdsWithin_of_forall fun c hc ↦ Real.sqrt_pos.mpr hc⟩
  have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ‖u‖ < 2 / Real.sqrt c :=
    ((tendsto_atTop.mp (Tendsto.const_mul_atTop zero_lt_two
      (tendsto_inv_nhdsGT_zero.comp hsqrt_tend))) (‖u‖ + 1)).mono fun c hc ↦ by
        dsimp only [comp_apply] at hc; rw [← div_eq_mul_inv] at hc; linarith
  refine ⟨hev, Tendsto.congr' ?_ (by simpa only [one_smul] using
      ((tendsto_sqrt_one_sub_zero u).mono_left nhdsWithin_le_nhds).smul_const u),
    Tendsto.congr' ?_ (by simpa using (((Real.continuous_sqrt.tendsto 0).mono_left
      nhdsWithin_le_nhds).mul_const (‖u‖ ^ 2)).div_const 2)⟩
  · filter_upwards [hev, self_mem_nhdsWithin] with c (hu_lt : ‖u‖ < 2 / Real.sqrt c) (hc : 0 < c)
    rw [dite_eq_left hc]; have hs := Real.sqrt_pos.mpr hc; ext i
    simp only [SphereSpace.coe_toScaledSphere_apply, PiLp.smul_apply, smul_eq_mul,
      coe_val_sphereLambert hc hu_lt, PiLp.add_apply, sphereEquatorialLift_def, Fin.snoc_castSucc,
      PiLp.single_apply, ite_eq_right (Fin.castSucc_ne_last i), mul_zero, add_zero]
    field_simp [hs.ne']
  · filter_upwards [hev, self_mem_nhdsWithin] with c (hu_lt : ‖u‖ < 2 / Real.sqrt c) (hc : 0 < c)
    rw [dite_eq_left hc]; have hs := Real.sqrt_pos.mpr hc
    simp only [SphereSpace.coe_toScaledSphere_apply, PiLp.smul_apply, smul_eq_mul,
      coe_val_sphereLambert hc hu_lt, PiLp.add_apply, sphereEquatorialLift_def, Fin.snoc_last,
      PiLp.single_apply, ↓reduceIte, mul_one, zero_add]
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    field_simp [hs.ne']; nlinarith [hsq]

/-- **Euclidean curvature limit (`c → 0⁻`)**: as `c → 𝓝[<] 0`, the rescaled spatial part
`(1 / √(-c)) • (hyperbolicLambert c u).toHyperboloid.2` converges to `u` and the rescaled time
offset `(1 / √(-c)) * ((hyperbolicLambert c u).toHyperboloid.1 - 1)` converges to `0`. -/
theorem tendsto_hyperbolicLambert_zero (u : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun c : ℝ ↦ (1 / Real.sqrt (-c)) •
      ((hyperbolicLambert c u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).2) (𝓝[<] 0) (𝓝 u) ∧
    Tendsto (fun c : ℝ ↦ (1 / Real.sqrt (-c)) *
      (((hyperbolicLambert c u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 - 1))
      (𝓝[<] 0) (𝓝 0) := by
  refine ⟨Tendsto.congr' ?_ (by simpa only [one_smul] using
      ((tendsto_sqrt_one_sub_zero u).mono_left nhdsWithin_le_nhds).smul_const u),
    Tendsto.congr' ?_ (by simpa using (((Real.continuous_sqrt.comp continuous_neg).tendsto
      0 |>.mono_left nhdsWithin_le_nhds).mul_const (‖u‖ ^ 2)).div_const 2)⟩
  · filter_upwards [self_mem_nhdsWithin] with c (hc : c < 0)
    have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    rw [coe_toHyperboloid_hyperbolicLambert hc u, smul_smul]; congr 1; field_simp [hs.ne']
  · filter_upwards [self_mem_nhdsWithin] with c (hc : c < 0)
    have hs := Real.sqrt_pos.mpr (neg_pos.mpr hc)
    have hsq : Real.sqrt (-c) * Real.sqrt (-c) = -c := Real.mul_self_sqrt (neg_pos.mpr hc).le
    rw [coe_toHyperboloid_hyperbolicLambert hc u]; field_simp [hs.ne']; nlinarith [hsq]

/-- Positive non-vacuity witness for `sphereLambert`: on `SphereSpace 2 1`, the vector
`u = EuclideanSpace.single 0 1` lies strictly inside `Metric.ball 0 2`, maps to
`(√3 / 2, 0, -1 / 2)` at distance `π / 3` from the south pole `-northPole`, satisfies exact
inversion, and preserves the positive area of `Metric.closedBall 0 1`. -/
theorem sphereLambert_witness :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖u‖ < 2 / Real.sqrt 1 ∧
    sphereLambertInv 1 (sphereLambert 1 u) = u ∧
    ((sphereLambert 1 u).val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2) = -1 / 2 ∧
    dist (-SphereSpace.northPole : SphereSpace 2 1) (sphereLambert 1 u) = Real.pi / 3 ∧
    μHE[2] (sphereLambert 1 '' Metric.closedBall 0 1) =
      μHE[2] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
    0 < μHE[2] (sphereLambert 1 '' Metric.closedBall 0 1) := by
  intro u; have hu_norm : ‖u‖ = 1 := by simp [u]
  have hu_lt : ‖u‖ < 2 / Real.sqrt 1 := by rw [hu_norm, Real.sqrt_one]; norm_num
  have harea : μHE[2] (sphereLambert 1 '' Metric.closedBall 0 1) =
      μHE[2] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    euclideanHausdorffMeasure_sphereLambert_image zero_lt_one measurableSet_closedBall
      fun v hv ↦ mem_ball_zero_iff.mpr
        (by rw [mem_closedBall_zero_iff] at hv; rw [Real.sqrt_one]; linarith)
  refine ⟨hu_lt, sphereLambertInv_sphereLambert zero_lt_one hu_lt, ?_, ?_, harea, ?_⟩
  · rw [coe_val_sphereLambert zero_lt_one hu_lt, hu_norm]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sphereEquatorialLift_def,
      Fin.snoc_last, PiLp.single_apply, ↓reduceIte, mul_one, zero_add]; norm_num
  · rw [dist_neg_northPole_sphereLambert zero_lt_one hu_lt, hu_norm, Real.sqrt_one, one_mul,
      Real.arcsin_eq_of_sin_eq Real.sin_pi_div_six
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]; ring
  · rw [harea, volume_eq_muHE2]
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).trans_le
      (measure_mono ball_subset_closedBall)

/-- Negative boundary witness for `sphereLambert`: outside the open disc `Metric.ball 0 (2 / √c)`
(`0 < c`), the algebraic discriminant `1 - c * ‖u‖² / 4` is nonpositive, `sphereLambert c`
collapses to `-northPole` (breaking injectivity on `closedBall 0 (2 / √c)` and failing round-trip
inversion), and `sphereLambertInv c` identifies `northPole` with `-northPole`. -/
theorem sphereLambert_boundary_failure {c : ℝ} (hc : 0 < c) :
    (∀ u : EuclideanSpace ℝ (Fin 2), 2 / Real.sqrt c ≤ ‖u‖ →
      1 - c * ‖u‖ ^ 2 / 4 ≤ 0 ∧
      sphereLambert c u = -SphereSpace.northPole ∧
      sphereLambertInv c (sphereLambert c u) ≠ u) ∧
    ¬ InjOn (sphereLambert c) (Metric.closedBall 0 (2 / Real.sqrt c)) ∧
    ¬ Injective (sphereLambertInv c) := by
  have hs := Real.sqrt_pos.mpr hc
  refine ⟨fun u hu ↦ ?_, fun hinj ↦ ?_, fun hinj ↦ ?_⟩
  · have h4 : 4 ≤ c * ‖u‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ((div_le_iff₀ hs).mp hu) 2
      rw [mul_pow, Real.sq_sqrt hc.le] at h2; linarith
    have hsp : sphereLambert c u = -SphereSpace.northPole :=
      sphereLambert_of_not fun h ↦ hu.not_gt h.2
    refine ⟨by linarith, hsp, fun hinv ↦ ?_⟩
    rw [hsp, sphereLambertInv_neg_northPole] at hinv
    have hn := congrArg norm hinv; rw [norm_zero] at hn; linarith [div_pos two_pos hs]
  · let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 / Real.sqrt c)
    have hu₀_norm : ‖u₀‖ = 2 / Real.sqrt c := by
      rw [PiLp.norm_single, Real.norm_of_nonneg (div_nonneg zero_le_two hs.le)]
    have heq := hinj (mem_closedBall_self (div_nonneg zero_le_two hs.le))
      (mem_closedBall_zero_iff.mpr hu₀_norm.le)
      (by rw [sphereLambert_zero, sphereLambert_of_not fun h ↦ h.2.not_ge hu₀_norm.ge])
    have hn := congrArg norm heq; rw [norm_zero, hu₀_norm] at hn; exact (div_pos two_pos hs).ne hn
  · have heq := hinj (sphereLambertInv_northPole c |>.trans (sphereLambertInv_neg_northPole c).symm)
    have hlast := congrArg (fun x : SphereSpace 2 c ↦
      (x.val : EuclideanSpace ℝ (Fin 3)) (Fin.last 2)) heq
    simp only [SphereSpace.coe_val_neg, SphereSpace.coe_val_northPole, PiLp.neg_apply,
      PiLp.single_apply, ↓reduceIte] at hlast; norm_num at hlast

/-- Positive non-vacuity witness for `hyperbolicLambert`: on `HyperbolicSpace 2 (-1)`, the vector
`u = EuclideanSpace.single 0 2` (outside the unit disc, witnessing global definition on `ℝ²`) maps
to hyperboloid time coordinate `3`, sits at distance `2 * arsinh 1` from `origin`, satisfies
exact inversion, and preserves the positive area of `Metric.closedBall 0 2`. -/
theorem hyperbolicLambert_witness :
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2
    ((hyperbolicLambert (-1) u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)).1 = 3 ∧
    hyperbolicLambertInv (-1) (hyperbolicLambert (-1) u) = u ∧
    dist (HyperbolicSpace.origin : HyperbolicSpace 2 (-1)) (hyperbolicLambert (-1) u) =
      2 * Real.arsinh 1 ∧
    μHE[2] (hyperbolicLambert (-1) '' Metric.closedBall 0 2) =
      μHE[2] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) ∧
    0 < μHE[2] (hyperbolicLambert (-1) '' Metric.closedBall 0 2) := by
  intro u; have hneg : (-1 : ℝ) < 0 := by norm_num
  have hu_norm : ‖u‖ = 2 := by simp [u]
  have harea : μHE[2] (hyperbolicLambert (-1) '' Metric.closedBall 0 2) =
      μHE[2] (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    euclideanHausdorffMeasure_hyperbolicLambert_image hneg measurableSet_closedBall
  refine ⟨?_, hyperbolicLambertInv_hyperbolicLambert hneg u, ?_, harea, ?_⟩
  · rw [coe_toHyperboloid_hyperbolicLambert hneg, hu_norm]; norm_num
  · rw [dist_origin_hyperbolicLambert hneg, hu_norm]; norm_num
  · rw [harea, volume_eq_muHE2]
    exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_two).trans_le
      (measure_mono ball_subset_closedBall)

end SpaceForm

end
