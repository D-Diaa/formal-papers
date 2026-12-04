module

public import PaperLib.Analysis.TwoEndsFurstenberg.TubeGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex

/-!
# Euclidean Tubes, Euclidean Boxes, and Complex Tubes

Geometric primitives for Kakeya and convex-packing volume estimates in `EuclideanSpace ℝ (Fin n)`
and `EuclideanSpace ℂ (Fin n)`:

1. **Euclidean tubes (`MeasureTheory.EuclideanTube`)**: closed cylindrical tubes of positive
   radius and length along a unit direction, convexity, compactness, bridge identities to infinite
   closed tubes `Metric.closedTube`, symmetry/translation/isometry equivariance, and exact
   Lebesgue volume formulas (including dimensions `1`, `2`, `3`).
2. **Euclidean boxes (`MeasureTheory.EuclideanBox`)**: closed rectangular parallelepipeds relative
   to an orthonormal frame, convexity, compactness, translation equivariance, axis-aligned
   constructors, and exact Lebesgue volume formulas.
3. **Complex tubes (`MeasureTheory.ComplexTube`)**: closed tubes around complex lines in
   `EuclideanSpace ℂ (Fin n)`, real convexity, compactness, volume-preserving identification
   `MeasureTheory.complexEuclideanEquivReal` with `EuclideanSpace ℝ (Fin (2 * n))`, and exact
   real `2 * n`-dimensional Lebesgue volume.

## Main declarations

- **Euclidean tubes**: `MeasureTheory.EuclideanTube`, `MeasureTheory.EuclideanTube.toSet`,
  `MeasureTheory.EuclideanTube.toSet_eq_closedTube_inter`,
  `MeasureTheory.EuclideanTube.toSet_subset_closedTube`,
  `MeasureTheory.EuclideanTube.negDir`, `MeasureTheory.EuclideanTube.vadd`,
  `MeasureTheory.EuclideanTube.mapLinearIsometryEquiv`,
  `MeasureTheory.EuclideanTube.volume_toSet`, `MeasureTheory.EuclideanTube.volume_real_toSet`,
  `MeasureTheory.EuclideanTube.volume_real_toSet_one`,
  `MeasureTheory.EuclideanTube.volume_real_toSet_two`,
  `MeasureTheory.EuclideanTube.volume_real_toSet_three`.
- **Euclidean boxes**: `MeasureTheory.EuclideanBox`, `MeasureTheory.EuclideanBox.toSet`,
  `MeasureTheory.EuclideanBox.vadd`, `MeasureTheory.EuclideanBox.toSet_vadd`,
  `MeasureTheory.EuclideanBox.axisBox`, `MeasureTheory.EuclideanBox.volume_toSet`,
  `MeasureTheory.EuclideanBox.volume_real_toSet`.
- **Complex tubes**: `MeasureTheory.complexEuclideanEquivReal`,
  `MeasureTheory.ComplexTube`, `MeasureTheory.ComplexTube.toSet`,
  `MeasureTheory.ComplexTube.volume_toSet`, `MeasureTheory.ComplexTube.volume_real_toSet`.
-/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal Pointwise InnerProductSpace BigOperators

namespace MeasureTheory

private lemma sub_convex_comb {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ}
    (hab : a + b = 1) (x y c : E) : a • x + b • y - c = a • (x - c) + b • (y - c) := by
  calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
    _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel

private lemma convex_comb_bound {a b A B r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hA : A ≤ r) (hB : B ≤ r) : a * A + b * B ≤ r := by
  calc a * A + b * B ≤ a * r + b * r :=
        add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private noncomputable def unitLineDecomp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : EuclideanSpace 𝕜 (Fin n)) (hu : ‖u‖ = 1)
    (bOrth : OrthonormalBasis (Fin (n - 1)) 𝕜 (𝕜 ∙ u)ᗮ) :
    EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin (n - 1))) :=
  let eLine : (𝕜 ∙ u) ≃ₗᵢ[𝕜] 𝕜 := (LinearIsometryEquiv.toSpanUnitSingleton u hu).symm
  let Φ : EuclideanSpace 𝕜 (Fin n) ≃ₗᵢ[𝕜] WithLp 2 (𝕜 × EuclideanSpace 𝕜 (Fin (n - 1))) :=
    (𝕜 ∙ u).orthogonalDecomposition.trans (LinearIsometryEquiv.withLpProdCongr 2 eLine bOrth.repr)
  { toLinearEquiv := Φ.toLinearEquiv.restrictScalars ℝ, norm_map' := Φ.norm_map }

private lemma unitLineDecomp_ofLp {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : EuclideanSpace 𝕜 (Fin n)) (hu : ‖u‖ = 1)
    (bOrth : OrthonormalBasis (Fin (n - 1)) 𝕜 (𝕜 ∙ u)ᗮ) (x : EuclideanSpace 𝕜 (Fin n)) :
    (unitLineDecomp u hu bOrth x).ofLp =
      ((LinearIsometryEquiv.toSpanUnitSingleton u hu).symm ((𝕜 ∙ u).orthogonalProjectionOnto x),
        bOrth.repr ((𝕜 ∙ u)ᗮ.orthogonalProjectionOnto x)) := by
  let eLine : (𝕜 ∙ u) ≃ₗᵢ[𝕜] 𝕜 := (LinearIsometryEquiv.toSpanUnitSingleton u hu).symm
  change (((𝕜 ∙ u).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2 eLine bOrth.repr)) x).ofLp = _
  simp only [LinearIsometryEquiv.trans_apply, Submodule.orthogonalDecomposition_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  rfl

private lemma unitLineDecomp_fst {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : EuclideanSpace 𝕜 (Fin n)) (hu : ‖u‖ = 1)
    (bOrth : OrthonormalBasis (Fin (n - 1)) 𝕜 (𝕜 ∙ u)ᗮ) (x : EuclideanSpace 𝕜 (Fin n)) :
    ((unitLineDecomp u hu bOrth x).ofLp).1 = ⟪u, x⟫_𝕜 := by
  let eLine : (𝕜 ∙ u) ≃ₗᵢ[𝕜] 𝕜 := (LinearIsometryEquiv.toSpanUnitSingleton u hu).symm
  have hp : (𝕜 ∙ u).orthogonalProjectionOnto x = eLine.symm ⟪u, x⟫_𝕜 := by
    ext; rw [Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_unit_singleton 𝕜 hu]; rfl
  rw [unitLineDecomp_ofLp, hp]
  exact eLine.apply_symm_apply _

private lemma unitLineDecomp_norm_snd {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (u : EuclideanSpace 𝕜 (Fin n)) (hu : ‖u‖ = 1)
    (bOrth : OrthonormalBasis (Fin (n - 1)) 𝕜 (𝕜 ∙ u)ᗮ) (x : EuclideanSpace 𝕜 (Fin n)) :
    ‖((unitLineDecomp u hu bOrth x).ofLp).2‖ = ‖x - ⟪u, x⟫_𝕜 • u‖ := by
  have hsub : ((𝕜 ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace 𝕜 (Fin n)) =
      x - ⟪u, x⟫_𝕜 • u := by
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal,
      sub_apply, ContinuousLinearMap.id_apply, Submodule.starProjection_unit_singleton 𝕜 hu]
  have hnorm : ‖(𝕜 ∙ u)ᗮ.orthogonalProjectionOnto x‖ =
      ‖((𝕜 ∙ u)ᗮ.orthogonalProjectionOnto x : EuclideanSpace 𝕜 (Fin n))‖ := rfl
  rw [unitLineDecomp_ofLp, bOrth.repr.norm_map, hnorm, hsub]

/-! ### 1. Euclidean tubes -/

/-- A closed cylindrical tube in `EuclideanSpace ℝ (Fin n)` with center, unit direction, positive
radius, and positive length. -/
@[ext]
structure EuclideanTube (n : ℕ) where
  /-- Center point of the tube. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- Unit direction vector along the tube axis. -/
  dir : EuclideanSpace ℝ (Fin n)
  /-- Cross-sectional radius of the tube. -/
  radius : ℝ
  /-- Total length of the tube along its axis. -/
  length : ℝ
  /-- The axis direction has unit Euclidean norm. -/
  norm_dir : ‖dir‖ = 1
  /-- The cross-sectional radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- The axis length is strictly positive. -/
  length_pos : 0 < length

namespace EuclideanTube

variable {n : ℕ}

/-- Every `EuclideanTube n` lives in ambient dimension `1 ≤ n`. -/
lemma one_le_dim (T : EuclideanTube n) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have h1 := T.norm_dir
  rw [Subsingleton.elim T.dir 0, norm_zero] at h1
  norm_num at h1

/-- The closed cylindrical subset of `EuclideanSpace ℝ (Fin n)` cut out by a `EuclideanTube n`. -/
def toSet (T : EuclideanTube n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ‖Metric.orthReject T.dir (x - T.center)‖ ≤ T.radius ∧
    |⟪x - T.center, T.dir⟫_ℝ| ≤ T.length / 2}

/-- Definitional unfolding of `EuclideanTube.toSet`. -/
lemma toSet_def (T : EuclideanTube n) :
    T.toSet = {x | ‖Metric.orthReject T.dir (x - T.center)‖ ≤ T.radius ∧
      |⟪x - T.center, T.dir⟫_ℝ| ≤ T.length / 2} := rfl

/-- Membership characterization for `EuclideanTube.toSet`. -/
@[simp, grind =]
lemma mem_toSet_iff {T : EuclideanTube n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ T.toSet ↔ ‖Metric.orthReject T.dir (x - T.center)‖ ≤ T.radius ∧
      |⟪x - T.center, T.dir⟫_ℝ| ≤ T.length / 2 := Iff.rfl

/-- The center of a Euclidean tube belongs to the tube. -/
lemma center_mem_toSet (T : EuclideanTube n) : T.center ∈ T.toSet := by
  simp only [mem_toSet_iff, sub_self, Metric.orthReject_zero_right, norm_zero, inner_zero_left,
    abs_zero]
  exact ⟨T.radius_pos.le, (half_pos T.length_pos).le⟩

/-- Every Euclidean tube is nonempty. -/
lemma nonempty_toSet (T : EuclideanTube n) : T.toSet.Nonempty := ⟨T.center, T.center_mem_toSet⟩

/-- Every Euclidean tube is convex. -/
theorem convex_toSet (T : EuclideanTube n) : Convex ℝ T.toSet := by
  intro x hx y hy a b ha hb hab
  rw [mem_toSet_iff] at hx hy ⊢
  rw [sub_convex_comb hab x y T.center]
  refine ⟨?_, ?_⟩
  · rw [Metric.orthReject_add, Metric.orthReject_smul, Metric.orthReject_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact convex_comb_bound ha hb hab hx.1 hy.1
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact convex_comb_bound ha hb hab hx.2 hy.2

/-- Every Euclidean tube is closed. -/
theorem isClosed_toSet (T : EuclideanTube n) : IsClosed T.toSet := by
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖Metric.orthReject T.dir (x - T.center)‖ := by simp only [Metric.orthReject_def]; fun_prop
  have h2 : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |⟪x - T.center, T.dir⟫_ℝ| := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- Every Euclidean tube lies in a closed ball centered at `T.center` of sharp circumradius
`√(T.radius ^ 2 + (T.length / 2) ^ 2)`. -/
theorem toSet_subset_closedBall (T : EuclideanTube n) :
    T.toSet ⊆ Metric.closedBall T.center √(T.radius ^ 2 + (T.length / 2) ^ 2) := by
  intro x hx
  rw [mem_toSet_iff] at hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hpyth := Metric.norm_sq_eq_inner_sq_add_norm_orthReject_sq T.norm_dir (x - T.center)
  have h1 : ⟪x - T.center, T.dir⟫_ℝ ^ 2 ≤ (T.length / 2) ^ 2 :=
    sq_le_sq.mpr (by simpa [abs_of_nonneg (half_pos T.length_pos).le] using hx.2)
  have h2 : ‖Metric.orthReject T.dir (x - T.center)‖ ^ 2 ≤ T.radius ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Metric.orthReject T.dir (x - T.center)), T.radius_pos])
      hx.1
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Every Euclidean tube is bounded. -/
theorem isBounded_toSet (T : EuclideanTube n) : Bornology.IsBounded T.toSet :=
  Metric.isBounded_closedBall.subset T.toSet_subset_closedBall

/-- Every Euclidean tube is compact. -/
theorem isCompact_toSet (T : EuclideanTube n) : IsCompact T.toSet :=
  Metric.isCompact_of_isClosed_isBounded T.isClosed_toSet T.isBounded_toSet

/-- Every Euclidean tube is Borel measurable. -/
theorem measurableSet_toSet (T : EuclideanTube n) : MeasurableSet T.toSet :=
  T.isClosed_toSet.measurableSet

/-- A Euclidean tube is the intersection of the infinite closed `Metric.closedTube` with the
axial slab `|⟪x - T.center, T.dir⟫_ℝ| ≤ T.length / 2`. -/
theorem toSet_eq_closedTube_inter (T : EuclideanTube n) :
    T.toSet = Metric.closedTube T.radius T.center T.dir ∩
      {x | |⟪x - T.center, T.dir⟫_ℝ| ≤ T.length / 2} := by
  ext x
  simp only [mem_toSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    Metric.mem_closedTube_iff_norm_orthReject_le T.norm_dir T.radius_pos.le]

/-- Every Euclidean tube is contained in the corresponding infinite `Metric.closedTube`. -/
theorem toSet_subset_closedTube (T : EuclideanTube n) :
    T.toSet ⊆ Metric.closedTube T.radius T.center T.dir := by
  rw [T.toSet_eq_closedTube_inter]
  exact Set.inter_subset_left

/-- Negating the axis direction of a Euclidean tube. -/
def negDir (T : EuclideanTube n) : EuclideanTube n :=
  { T with dir := -T.dir, norm_dir := by simp [T.norm_dir] }

/-- Negating the axis direction leaves `EuclideanTube.toSet` unchanged. -/
@[simp]
theorem toSet_negDir (T : EuclideanTube n) : T.negDir.toSet = T.toSet := by
  ext x; simp [negDir, Metric.orthReject_neg_left]

/-- Translating a Euclidean tube by a vector `v`. -/
def vadd (v : EuclideanSpace ℝ (Fin n)) (T : EuclideanTube n) : EuclideanTube n :=
  { T with center := v + T.center }

/-- Translating a Euclidean tube by `v` translates its underlying set by `v`. -/
@[simp]
theorem toSet_vadd (v : EuclideanSpace ℝ (Fin n)) (T : EuclideanTube n) :
    (T.vadd v).toSet = v +ᵥ T.toSet := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  simp [vadd, sub_add_eq_sub_sub]

/-- Mapping a Euclidean tube along a linear isometry equivalence. -/
def mapLinearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (T : EuclideanTube n) :
    EuclideanTube m :=
  { center := U T.center, dir := U T.dir, radius := T.radius, length := T.length,
    norm_dir := by simp [T.norm_dir], radius_pos := T.radius_pos, length_pos := T.length_pos }

/-- Mapping a Euclidean tube along a linear isometry equivalence `U` pushes its set forward by
`U`. -/
@[simp]
theorem toSet_mapLinearIsometryEquiv {m : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (T : EuclideanTube n) :
    (T.mapLinearIsometryEquiv U).toSet = U '' T.toSet := by
  have himg (x : EuclideanSpace ℝ (Fin n)) :
      Metric.orthReject (U T.dir) (U x - U T.center) =
        U (Metric.orthReject T.dir (x - T.center)) := by
    simp only [Metric.orthReject_apply, ← map_sub, U.inner_map_map, ← map_smul]
  ext y
  refine ⟨fun hy ↦ ⟨U.symm y, ?_, U.apply_symm_apply y⟩, ?_⟩
  · rw [mem_toSet_iff] at hy ⊢; simp only [mapLinearIsometryEquiv] at hy
    have h1 := himg (U.symm y); rw [U.apply_symm_apply] at h1
    have h2 : ⟪U.symm y - T.center, T.dir⟫_ℝ = ⟪y - U T.center, U T.dir⟫_ℝ := by
      rw [← U.inner_map_map, map_sub, U.apply_symm_apply]
    rwa [← U.norm_map, ← h1, h2]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_toSet_iff] at hx ⊢; simp only [mapLinearIsometryEquiv]
    rwa [himg, U.norm_map, ← map_sub, U.inner_map_map]

/-- Exact Lebesgue volume of a Euclidean tube in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_toSet (T : EuclideanTube n) :
    volume T.toSet = ENNReal.ofReal T.length * ENNReal.ofReal (T.radius ^ (n - 1)) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  have hn : 1 ≤ n := T.one_le_dim
  have hu_ne : T.dir ≠ 0 := fun h0 ↦ by have h1 := T.norm_dir; simp [h0] at h1
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let bOrth : OrthonormalBasis (Fin (n - 1)) ℝ (ℝ ∙ T.dir)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1) hu_ne
  let Ψ : EuclideanSpace ℝ (Fin n) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin (n - 1)) :=
    (Homeomorph.subRight T.center).toMeasurableEquiv.trans
      ((unitLineDecomp T.dir T.norm_dir bOrth).toMeasurableEquiv.trans
        (MeasurableEquiv.toLp 2 _).symm)
  have hΨ_mp : MeasurePreserving Ψ :=
    ((WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin (n - 1)))).comp
      (unitLineDecomp T.dir T.norm_dir bOrth).measurePreserving).comp
      (measurePreserving_sub_right volume T.center)
  have hpre : T.toSet =
      Ψ ⁻¹' (Set.Icc (-(T.length / 2)) (T.length / 2) ×ˢ Metric.closedBall 0 T.radius) := by
    ext x
    have h1 : (Ψ x).1 = ⟪x - T.center, T.dir⟫_ℝ := by
      change ((unitLineDecomp T.dir T.norm_dir bOrth (x - T.center)).ofLp).1 = _
      rw [unitLineDecomp_fst, real_inner_comm]
    have h2 : ‖(Ψ x).2‖ = ‖Metric.orthReject T.dir (x - T.center)‖ := by
      change ‖((unitLineDecomp T.dir T.norm_dir bOrth (x - T.center)).ofLp).2‖ = _
      rw [unitLineDecomp_norm_snd, Metric.orthReject_apply, real_inner_comm]
    simp only [mem_toSet_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Icc,
      Metric.mem_closedBall, dist_zero_right, h1, h2, abs_le]
    tauto
  rw [hpre, hΨ_mp.measure_preimage
    (measurableSet_Icc.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    show T.length / 2 - -(T.length / 2) = T.length by ring,
    Measure.addHaar_closedBall' volume 0 T.radius_pos.le, finrank_euclideanSpace_fin, mul_assoc]

/-- Exact real-valued Lebesgue volume of a Euclidean tube in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_real_toSet (T : EuclideanTube n) :
    volume.real T.toSet = T.length * T.radius ^ (n - 1) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) 1) := by
  simp only [Measure.real, T.volume_toSet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal T.length_pos.le,
    ENNReal.toReal_ofReal (pow_nonneg T.radius_pos.le _), mul_assoc]

/-- Every Euclidean tube has strictly positive Lebesgue volume. -/
theorem volume_toSet_pos (T : EuclideanTube n) : 0 < volume T.toSet := by
  rw [T.volume_toSet]
  exact ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr T.length_pos).ne'
    (ENNReal.ofReal_pos.mpr (pow_pos T.radius_pos _)).ne').ne'
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'

/-- Every Euclidean tube has finite Lebesgue volume. -/
theorem volume_toSet_lt_top (T : EuclideanTube n) : volume T.toSet < ⊤ :=
  T.isBounded_toSet.measure_lt_top

/-- Every Euclidean tube has strictly positive real-valued Lebesgue volume. -/
theorem volume_real_toSet_pos (T : EuclideanTube n) : 0 < volume.real T.toSet :=
  ENNReal.toReal_pos T.volume_toSet_pos.ne' T.volume_toSet_lt_top.ne

/-- Exact 1-dimensional length of a 1-dimensional Euclidean tube: `T.length`. -/
theorem volume_real_toSet_one (T : EuclideanTube 1) :
    volume.real T.toSet = T.length := by
  have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
    ext x; simp [Subsingleton.elim x 0]
  rw [T.volume_real_toSet, show (1 - 1 : ℕ) = 0 from rfl, pow_zero, mul_one, Measure.real,
    hball, volume_euclideanSpace_eq_dirac (Fin 0)]
  simp

/-- Exact planar area of a 2-dimensional Euclidean tube: `2 * T.radius * T.length`. -/
theorem volume_real_toSet_two (T : EuclideanTube 2) :
    volume.real T.toSet = 2 * T.radius * T.length := by
  have hpre : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Set.mem_preimage, MeasurableEquiv.toLp_symm_apply, Set.mem_pi,
      Set.mem_univ, forall_true_left, Fin.forall_fin_one, Set.mem_Icc]
    rw [Real.sqrt_sq_eq_abs, abs_le]
  have h1 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
    rw [Measure.real, hpre,
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi, Fin.prod_univ_one, Real.volume_Icc]
    norm_num
  rw [T.volume_real_toSet, h1]; norm_num; ring

/-- Exact 3-dimensional volume of a 3-dimensional Euclidean tube:
`Real.pi * T.radius ^ 2 * T.length`. -/
theorem volume_real_toSet_three (T : EuclideanTube 3) :
    volume.real T.toSet = Real.pi * T.radius ^ 2 * T.length := by
  have h2 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_closedBall_fin_two, Real.pi_nonneg]
  rw [T.volume_real_toSet, h2]; norm_num; ring

end EuclideanTube

/-! ### 2. Euclidean boxes -/

/-- A closed rectangular box in `EuclideanSpace ℝ (Fin n)` specified by its center, an
orthonormal frame, and positive half-widths along each frame axis. -/
@[ext]
structure EuclideanBox (n : ℕ) where
  /-- Center point of the box. -/
  center : EuclideanSpace ℝ (Fin n)
  /-- Orthonormal frame of box axes. -/
  frame : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))
  /-- Positive half-widths along each axis of `frame`. -/
  halfWidth : Fin n → ℝ
  /-- Each half-width is strictly positive. -/
  halfWidth_pos : ∀ i, 0 < halfWidth i

namespace EuclideanBox

variable {n : ℕ}

/-- The closed rectangular parallelepiped in `EuclideanSpace ℝ (Fin n)` cut out by a
`EuclideanBox n`. -/
def toSet (B : EuclideanBox n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.halfWidth i}

/-- Definitional unfolding of `EuclideanBox.toSet`. -/
lemma toSet_def (B : EuclideanBox n) :
    B.toSet = {x | ∀ i : Fin n, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.halfWidth i} := rfl

/-- Membership characterization for `EuclideanBox.toSet`. -/
@[simp, grind =]
lemma mem_toSet_iff {B : EuclideanBox n} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ B.toSet ↔ ∀ i : Fin n, |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.halfWidth i := Iff.rfl

/-- The center of a Euclidean box belongs to the box. -/
lemma center_mem_toSet (B : EuclideanBox n) : B.center ∈ B.toSet := fun i ↦ by
  simp only [sub_self, inner_zero_left, abs_zero]
  exact (B.halfWidth_pos i).le

/-- Every Euclidean box is nonempty. -/
lemma nonempty_toSet (B : EuclideanBox n) : B.toSet.Nonempty := ⟨B.center, B.center_mem_toSet⟩

/-- Every Euclidean box is convex. -/
theorem convex_toSet (B : EuclideanBox n) : Convex ℝ B.toSet := by
  intro x hx y hy a b ha hb hab i
  rw [sub_convex_comb hab x y B.center, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact convex_comb_bound ha hb hab (hx i) (hy i)

/-- Every Euclidean box is closed. -/
theorem isClosed_toSet (B : EuclideanBox n) : IsClosed B.toSet := by
  have heq : B.toSet = ⋂ i : Fin n, {x | |⟪x - B.center, B.frame i⟫_ℝ| ≤ B.halfWidth i} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

/-- Every Euclidean box is contained in a closed ball centered at `B.center`. -/
theorem toSet_subset_closedBall (B : EuclideanBox n) :
    B.toSet ⊆ Metric.closedBall B.center √(∑ i : Fin n, B.halfWidth i ^ 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm : ‖x - B.center‖ ^ 2 = ∑ i : Fin n, |⟪x - B.center, B.frame i⟫_ℝ| ^ 2 := by
    rw [← B.frame.repr.norm_map, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq_abs, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  refine Real.le_sqrt_of_sq_le (hnorm.le.trans (Finset.sum_le_sum fun i _ ↦ ?_))
  exact sq_le_sq' (by linarith [abs_nonneg ⟪x - B.center, B.frame i⟫_ℝ, B.halfWidth_pos i]) (hx i)

/-- Every Euclidean box is bounded. -/
theorem isBounded_toSet (B : EuclideanBox n) : Bornology.IsBounded B.toSet :=
  Metric.isBounded_closedBall.subset B.toSet_subset_closedBall

/-- Every Euclidean box is compact. -/
theorem isCompact_toSet (B : EuclideanBox n) : IsCompact B.toSet :=
  Metric.isCompact_of_isClosed_isBounded B.isClosed_toSet B.isBounded_toSet

/-- Every Euclidean box is Borel measurable. -/
theorem measurableSet_toSet (B : EuclideanBox n) : MeasurableSet B.toSet :=
  B.isClosed_toSet.measurableSet

/-- Translating a Euclidean box by a vector `v`. -/
def vadd (v : EuclideanSpace ℝ (Fin n)) (B : EuclideanBox n) : EuclideanBox n :=
  { B with center := v + B.center }

/-- Translating a Euclidean box by `v` translates its underlying set by `v`. -/
@[simp]
theorem toSet_vadd (v : EuclideanSpace ℝ (Fin n)) (B : EuclideanBox n) :
    (B.vadd v).toSet = v +ᵥ B.toSet := by
  ext x
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
  simp [vadd, sub_add_eq_sub_sub]

/-- Axis-aligned Euclidean box with given center and positive coordinate half-widths. -/
noncomputable def axisBox (center : EuclideanSpace ℝ (Fin n)) (halfWidth : Fin n → ℝ)
    (halfWidth_pos : ∀ i, 0 < halfWidth i) : EuclideanBox n where
  center := center
  frame := EuclideanSpace.basisFun (Fin n) ℝ
  halfWidth := halfWidth
  halfWidth_pos := halfWidth_pos

/-- Center projection of `EuclideanBox.axisBox`. -/
@[simp] lemma axisBox_center (center : EuclideanSpace ℝ (Fin n)) (halfWidth : Fin n → ℝ)
    (halfWidth_pos : ∀ i, 0 < halfWidth i) :
    (axisBox center halfWidth halfWidth_pos).center = center := rfl

/-- Frame projection of `EuclideanBox.axisBox`. -/
@[simp] lemma axisBox_frame (center : EuclideanSpace ℝ (Fin n)) (halfWidth : Fin n → ℝ)
    (halfWidth_pos : ∀ i, 0 < halfWidth i) :
    (axisBox center halfWidth halfWidth_pos).frame = EuclideanSpace.basisFun (Fin n) ℝ := rfl

/-- Half-width projection of `EuclideanBox.axisBox`. -/
@[simp] lemma axisBox_halfWidth (center : EuclideanSpace ℝ (Fin n)) (halfWidth : Fin n → ℝ)
    (halfWidth_pos : ∀ i, 0 < halfWidth i) :
    (axisBox center halfWidth halfWidth_pos).halfWidth = halfWidth := rfl

/-- Membership characterization for an axis-aligned `EuclideanBox.axisBox`. -/
lemma mem_toSet_axisBox_iff {center x : EuclideanSpace ℝ (Fin n)} {halfWidth : Fin n → ℝ}
    {halfWidth_pos : ∀ i, 0 < halfWidth i} :
    x ∈ (axisBox center halfWidth halfWidth_pos).toSet ↔
      ∀ i : Fin n, |x i - center i| ≤ halfWidth i := by
  simp only [mem_toSet_iff, axisBox_center, axisBox_frame, axisBox_halfWidth]
  refine forall_congr' fun i ↦ ?_
  rw [real_inner_comm, ← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]; rfl

/-- Exact Lebesgue volume of a Euclidean box: `∏ i, ENNReal.ofReal (2 * B.halfWidth i)`. -/
theorem volume_toSet (B : EuclideanBox n) :
    volume B.toSet = ∏ i : Fin n, ENNReal.ofReal (2 * B.halfWidth i) := by
  let Ψ : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) :=
    (Homeomorph.subRight B.center).toMeasurableEquiv.trans
      (B.frame.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm)
  have hΨ_mp : MeasurePreserving Ψ :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).comp
      B.frame.measurePreserving_measurableEquiv).comp (measurePreserving_sub_right volume B.center)
  have hΨ_apply (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
      Ψ x i = ⟪x - B.center, B.frame i⟫_ℝ := by
    change (B.frame.repr (x - B.center)) i = ⟪x - B.center, B.frame i⟫_ℝ
    rw [OrthonormalBasis.repr_apply_apply, real_inner_comm]
  have hpre : B.toSet = Ψ ⁻¹' Set.univ.pi (fun i ↦ Set.Icc (-B.halfWidth i) (B.halfWidth i)) := by
    ext x; simp [mem_toSet_iff, hΨ_apply, abs_le, Pi.le_def, forall_and]
  rw [hpre, hΨ_mp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Real.volume_Icc]; congr 1; ring

/-- Exact real-valued Lebesgue volume of a Euclidean box: `∏ i, 2 * B.halfWidth i`. -/
theorem volume_real_toSet (B : EuclideanBox n) :
    volume.real B.toSet = ∏ i : Fin n, (2 * B.halfWidth i) := by
  simp only [Measure.real, B.volume_toSet, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (by linarith [B.halfWidth_pos i])

/-- Every Euclidean box has strictly positive Lebesgue volume. -/
theorem volume_toSet_pos (B : EuclideanBox n) : 0 < volume B.toSet := by
  rw [B.volume_toSet, pos_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    (ENNReal.ofReal_pos.mpr (by linarith [B.halfWidth_pos i])).ne'

/-- Every Euclidean box has finite Lebesgue volume. -/
theorem volume_toSet_lt_top (B : EuclideanBox n) : volume B.toSet < ⊤ :=
  B.isBounded_toSet.measure_lt_top

/-- Every Euclidean box has strictly positive real-valued Lebesgue volume. -/
theorem volume_real_toSet_pos (B : EuclideanBox n) : 0 < volume.real B.toSet :=
  ENNReal.toReal_pos B.volume_toSet_pos.ne' B.volume_toSet_lt_top.ne

end EuclideanBox

/-! ### 3. Complex tubes and real Euclidean identification -/

/-- Canonical $\mathbb{R}$-linear isometric equivalence identifying `EuclideanSpace ℂ (Fin n)` with
`EuclideanSpace ℝ (Fin (2 * n))`. -/
noncomputable def complexEuclideanEquivReal (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) :=
  TauCeti.complexEuclideanRealLinearIsometryEquiv n

/-- Definitional unfolding of `MeasureTheory.complexEuclideanEquivReal`. -/
lemma complexEuclideanEquivReal_def (n : ℕ) :
    complexEuclideanEquivReal n = TauCeti.complexEuclideanRealLinearIsometryEquiv n := rfl

/-- `MeasureTheory.complexEuclideanEquivReal n` preserves Lebesgue volume. -/
theorem measurePreserving_complexEuclideanEquivReal (n : ℕ) :
    MeasurePreserving (complexEuclideanEquivReal n) :=
  (complexEuclideanEquivReal n).measurePreserving

/-- Pushing a set forward under `MeasureTheory.complexEuclideanEquivReal n` preserves volume. -/
@[simp]
theorem volume_image_complexEuclideanEquivReal (n : ℕ) (s : Set (EuclideanSpace ℂ (Fin n))) :
    volume (complexEuclideanEquivReal n '' s) = volume s := by
  rw [LinearIsometryEquiv.image_eq_preimage_symm]
  exact (complexEuclideanEquivReal n).symm.measurePreserving.measure_preimage_emb
    (complexEuclideanEquivReal n).symm.toHomeomorph.measurableEmbedding s

/-- Pushing a set forward under `MeasureTheory.complexEuclideanEquivReal n` preserves real-valued
volume. -/
@[simp]
theorem volume_real_image_complexEuclideanEquivReal (n : ℕ) (s : Set (EuclideanSpace ℂ (Fin n))) :
    volume.real (complexEuclideanEquivReal n '' s) = volume.real s := by simp [Measure.real]

/-- A closed complex tube in `EuclideanSpace ℂ (Fin n)` with center, complex unit direction,
transverse radius, and longitudinal diameter. -/
@[ext]
structure ComplexTube (n : ℕ) where
  /-- Center point of the complex tube. -/
  center : EuclideanSpace ℂ (Fin n)
  /-- Complex unit vector along the axis of the tube. -/
  dir : EuclideanSpace ℂ (Fin n)
  /-- Transverse Euclidean radius orthogonal to `dir`. -/
  radius : ℝ
  /-- Longitudinal diameter along the complex line spanned by `dir`. -/
  length : ℝ
  /-- The complex axis direction has unit norm. -/
  norm_dir : ‖dir‖ = 1
  /-- The transverse radius is strictly positive. -/
  radius_pos : 0 < radius
  /-- The longitudinal diameter is strictly positive. -/
  length_pos : 0 < length

namespace ComplexTube

variable {n : ℕ}

/-- Every `ComplexTube n` lives in complex dimension `1 ≤ n`. -/
lemma one_le_dim (T : ComplexTube n) : 1 ≤ n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have h1 := T.norm_dir
  rw [Subsingleton.elim T.dir 0, norm_zero] at h1
  norm_num at h1

/-- The closed subset of `EuclideanSpace ℂ (Fin n)` cut out by a `ComplexTube n`. -/
def toSet (T : ComplexTube n) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | ‖z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir‖ ≤ T.radius ∧
    ‖⟪T.dir, z - T.center⟫_ℂ‖ ≤ T.length / 2}

/-- Definitional unfolding of `ComplexTube.toSet`. -/
lemma toSet_def (T : ComplexTube n) :
    T.toSet = {z | ‖z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir‖ ≤ T.radius ∧
      ‖⟪T.dir, z - T.center⟫_ℂ‖ ≤ T.length / 2} := rfl

/-- Membership characterization for `ComplexTube.toSet`. -/
@[simp, grind =]
lemma mem_toSet_iff {T : ComplexTube n} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ T.toSet ↔ ‖z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir‖ ≤ T.radius ∧
      ‖⟪T.dir, z - T.center⟫_ℂ‖ ≤ T.length / 2 := Iff.rfl

/-- The center of a complex tube belongs to the tube. -/
lemma center_mem_toSet (T : ComplexTube n) : T.center ∈ T.toSet := by
  simp only [mem_toSet_iff, sub_self, inner_zero_right, zero_smul, norm_zero]
  exact ⟨T.radius_pos.le, (half_pos T.length_pos).le⟩

/-- Every complex tube is nonempty. -/
lemma nonempty_toSet (T : ComplexTube n) : T.toSet.Nonempty := ⟨T.center, T.center_mem_toSet⟩

/-- Every complex tube is convex over `ℝ`. -/
theorem convex_toSet (T : ComplexTube n) : Convex ℝ T.toSet := by
  intro w hw z hz a b ha hb hab
  rw [mem_toSet_iff] at hw hz ⊢
  rw [sub_convex_comb hab w z T.center]
  have hsmul : ⟪T.dir, a • (w - T.center) + b • (z - T.center)⟫_ℂ =
      (a : ℂ) * ⟪T.dir, w - T.center⟫_ℂ + (b : ℂ) * ⟪T.dir, z - T.center⟫_ℂ := by
    rw [inner_add_right, ← algebraMap_smul ℂ a (w - T.center),
      ← algebraMap_smul ℂ b (z - T.center), Complex.coe_algebraMap, inner_smul_right,
      inner_smul_right]
  refine ⟨?_, ?_⟩
  · have hproj : a • (w - T.center) + b • (z - T.center) -
        ⟪T.dir, a • (w - T.center) + b • (z - T.center)⟫_ℂ • T.dir =
        a • (w - T.center - ⟪T.dir, w - T.center⟫_ℂ • T.dir) +
          b • (z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir) := by
      rw [hsmul]
      simp only [← smul_eq_mul, smul_assoc, Complex.coe_smul, add_smul, smul_sub]
      module
    rw [hproj]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact convex_comb_bound ha hb hab hw.1 hz.1
  · rw [hsmul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    exact convex_comb_bound ha hb hab hw.2 hz.2

/-- Every complex tube is closed. -/
theorem isClosed_toSet (T : ComplexTube n) : IsClosed T.toSet := by
  have h1 : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦
      ‖z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir‖ := by fun_prop
  have h2 : Continuous fun z : EuclideanSpace ℂ (Fin n) ↦ ‖⟪T.dir, z - T.center⟫_ℂ‖ := by fun_prop
  exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)

/-- Every complex tube lies in a closed ball centered at `T.center` of sharp circumradius
`√(T.radius ^ 2 + (T.length / 2) ^ 2)`. -/
theorem toSet_subset_closedBall (T : ComplexTube n) :
    T.toSet ⊆ Metric.closedBall T.center √(T.radius ^ 2 + (T.length / 2) ^ 2) := by
  intro z hz
  rw [mem_toSet_iff] at hz
  rw [Metric.mem_closedBall, dist_eq_norm]
  set w : EuclideanSpace ℂ (Fin n) := z - T.center
  set c : ℂ := ⟪T.dir, w⟫_ℂ
  have horth : ⟪w - c • T.dir, c • T.dir⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, T.norm_dir]
    simp [c, inner_conj_symm]; ring
  have hpyth : ‖w‖ ^ 2 = ‖w - c • T.dir‖ ^ 2 + ‖c‖ ^ 2 := by
    conv_lhs => rw [show w = (w - c • T.dir) + c • T.dir from (sub_add_cancel w _).symm]
    simp_rw [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, norm_smul, T.norm_dir,
      mul_one]
  have h1 : ‖c‖ ^ 2 ≤ (T.length / 2) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg c, half_pos T.length_pos]) hz.2
  have h2 : ‖w - c • T.dir‖ ^ 2 ≤ T.radius ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (w - c • T.dir), T.radius_pos]) hz.1
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- Every complex tube is bounded. -/
theorem isBounded_toSet (T : ComplexTube n) : Bornology.IsBounded T.toSet :=
  Metric.isBounded_closedBall.subset T.toSet_subset_closedBall

/-- Every complex tube is compact. -/
theorem isCompact_toSet (T : ComplexTube n) : IsCompact T.toSet :=
  Metric.isCompact_of_isClosed_isBounded T.isClosed_toSet T.isBounded_toSet

/-- Every complex tube is Borel measurable. -/
theorem measurableSet_toSet (T : ComplexTube n) : MeasurableSet T.toSet :=
  T.isClosed_toSet.measurableSet

/-- Exact Lebesgue volume of a complex tube in `EuclideanSpace ℂ (Fin n)`. -/
theorem volume_toSet (T : ComplexTube n) :
    volume T.toSet = ENNReal.ofReal (Real.pi * (T.length / 2) ^ 2) *
      ENNReal.ofReal (T.radius ^ (2 * (n - 1))) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * (n - 1)))) 1) := by
  have hn : 1 ≤ n := T.one_le_dim
  have hu_ne : T.dir ≠ 0 := fun h0 ↦ by have h1 := T.norm_dir; simp [h0] at h1
  have _ : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = (n - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let bOrth : OrthonormalBasis (Fin (n - 1)) ℂ (ℂ ∙ T.dir)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton (n - 1) hu_ne
  let Ψ : EuclideanSpace ℂ (Fin n) ≃ᵐ ℂ × EuclideanSpace ℂ (Fin (n - 1)) :=
    (Homeomorph.subRight T.center).toMeasurableEquiv.trans
      ((unitLineDecomp T.dir T.norm_dir bOrth).toMeasurableEquiv.trans
        (MeasurableEquiv.toLp 2 _).symm)
  have hΨ_mp : MeasurePreserving Ψ :=
    ((WithLp.volume_preserving_ofLp ℂ (EuclideanSpace ℂ (Fin (n - 1)))).comp
      (unitLineDecomp T.dir T.norm_dir bOrth).measurePreserving).comp
      (measurePreserving_sub_right volume T.center)
  have hpre : T.toSet = Ψ ⁻¹' (Metric.closedBall (0 : ℂ) (T.length / 2) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) T.radius) := by
    ext z
    have h1 : (Ψ z).1 = ⟪T.dir, z - T.center⟫_ℂ :=
      unitLineDecomp_fst T.dir T.norm_dir bOrth (z - T.center)
    have h2 : ‖(Ψ z).2‖ = ‖z - T.center - ⟪T.dir, z - T.center⟫_ℂ • T.dir‖ :=
      unitLineDecomp_norm_snd T.dir T.norm_dir bOrth (z - T.center)
    simp only [mem_toSet_iff, Set.mem_preimage, Set.mem_prod, Metric.mem_closedBall,
      dist_zero_right, h1, h2]
    exact and_comm
  have hball_complex :
      volume (Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) T.radius) =
        ENNReal.ofReal (T.radius ^ (2 * (n - 1))) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * (n - 1)))) 1) := by
    have himg : complexEuclideanEquivReal (n - 1) ''
          Metric.closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) T.radius =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * (n - 1)))) T.radius := by simp
    rw [← volume_image_complexEuclideanEquivReal, himg,
      Measure.addHaar_closedBall' volume 0 T.radius_pos.le, finrank_euclideanSpace_fin]
  rw [hpre, hΨ_mp.measure_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Complex.volume_closedBall, hball_complex,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi,
    ← ENNReal.ofReal_pow (half_pos T.length_pos).le,
    mul_comm (ENNReal.ofReal ((T.length / 2) ^ 2)) (ENNReal.ofReal Real.pi),
    ← ENNReal.ofReal_mul Real.pi_pos.le, mul_assoc]

/-- Exact real-valued Lebesgue volume of a complex tube in `EuclideanSpace ℂ (Fin n)`. -/
theorem volume_real_toSet (T : ComplexTube n) :
    volume.real T.toSet = Real.pi * (T.length / 2) ^ 2 * T.radius ^ (2 * (n - 1)) *
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (2 * (n - 1)))) 1) := by
  simp only [Measure.real, T.volume_toSet, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg Real.pi_pos.le (sq_nonneg _)),
    ENNReal.toReal_ofReal (pow_nonneg T.radius_pos.le _), mul_assoc]

/-- Every complex tube has strictly positive Lebesgue volume. -/
theorem volume_toSet_pos (T : ComplexTube n) : 0 < volume T.toSet := by
  rw [T.volume_toSet]
  exact ENNReal.mul_pos (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (mul_pos Real.pi_pos (sq_pos_of_pos (half_pos T.length_pos)))).ne'
    (ENNReal.ofReal_pos.mpr (pow_pos T.radius_pos _)).ne').ne'
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'

/-- Every complex tube has finite Lebesgue volume. -/
theorem volume_toSet_lt_top (T : ComplexTube n) : volume T.toSet < ⊤ :=
  T.isBounded_toSet.measure_lt_top

/-- Every complex tube has strictly positive real-valued Lebesgue volume. -/
theorem volume_real_toSet_pos (T : ComplexTube n) : 0 < volume.real T.toSet :=
  ENNReal.toReal_pos T.volume_toSet_pos.ne' T.volume_toSet_lt_top.ne

end ComplexTube

end MeasureTheory
