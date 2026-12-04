module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Planar Voronoi Cell Area, Ridge Length, SSI Disc Bounds, and Sector Dissection

This module develops area, ridge-length, separation-disc, and sector-dissection theory for
planar Voronoi cells on `EuclideanSpace ℝ (Fin 2)`:

- **Ridge length and finiteness (`Metric.voronoiRidgeLength`)**: the one-dimensional Hausdorff
  length $\mathcal{H}^1(V(x \mid S) \cap V(y \mid S))$ of a shared planar Voronoi boundary ridge,
  nonnegativity, symmetry, compactness and boundedness helpers
  (`Metric.isCompact_voronoiCell_of_isBounded`, `Metric.isBounded_inter_voronoiCell_left`),
  isometric identification of a shared ridge with a compact subset of $\mathbb{R}$, and finiteness
  (`Metric.hausdorffMeasure_one_voronoiCell_inter_lt_top`).
- **Hard-core separation disc containment and strict area bound**: closed ball containment in
  open and closed Voronoi cells under $2r < d(x, z)$
  (`Metric.closedBall_subset_openVoronoiCell_of_two_mul_lt_dist`,
  `Metric.closedBall_subset_voronoiCell_of_two_mul_lt_dist`), and the strict area lower bound
  $\pi r^2 < \mathrm{vol}(V(x \mid S))$ for finite bounded cells
  (`Metric.pi_mul_sq_lt_volumeReal_voronoiCell_of_ssi`).
- **Voronoi sectors and area dissection (`Metric.voronoiSector`)**: triangular sectors radiating
  from $x$ to shared ridges $V(x \mid S) \cap V(z \mid S)$, exact sector area
  $\mathrm{vol}(T(x, z \mid S)) = \frac{1}{4}\ell(x, z \mid S)\,d(x, z)$ via an adapted orthonormal
  frame and Tonelli integration (`Metric.volumeReal_voronoiSector_eq_quarter_ridge_mul_dist`),
  finite-bounded cell sector union (`Metric.voronoiCell_eq_biUnion_voronoiSector_of_isBounded`),
  Lebesgue-null pairwise sector overlaps (`Metric.volume_inter_voronoiSector_eq_zero`), and the
  planar Voronoi cell area summation formula
  (`Metric.volumeReal_voronoiCell_eq_sum_quarter_ridge_mul_dist`).
- **Domain-authentic planar witnesses**: the bounded five-site unit-cross cell $[-1/2, 1/2]^2$
  around $0$ with area $1$ and four unit-length ridges, and the unbounded two-site half-plane cell
  for $\{0, (1, 0)\}$.

## Main declarations

- `Metric.voronoiRidgeLength`, `Metric.voronoiRidgeLength_def`, `Metric.voronoiRidgeLength_nonneg`,
  `Metric.voronoiRidgeLength_comm`, `Metric.isCompact_voronoiCell_of_isBounded`,
  `Metric.isBounded_inter_voronoiCell_left`, `Metric.hausdorffMeasure_one_voronoiCell_inter_lt_top`.
- `Metric.closedBall_subset_openVoronoiCell_of_two_mul_lt_dist`,
  `Metric.closedBall_subset_voronoiCell_of_two_mul_lt_dist`,
  `Metric.pi_mul_sq_lt_volumeReal_voronoiCell_of_ssi`.
- `Metric.voronoiSector`, `Metric.voronoiSector_def`, `Metric.mem_voronoiSector_iff`,
  `Metric.volumeReal_voronoiSector_eq_quarter_ridge_mul_dist`,
  `Metric.voronoiCell_eq_biUnion_voronoiSector_of_isBounded`,
  `Metric.volume_inter_voronoiSector_eq_zero`,
  `Metric.volumeReal_voronoiCell_eq_sum_quarter_ridge_mul_dist`.
- `Metric.voronoiCrossWitness`, `Metric.voronoiHalfPlaneWitness`, and their explicit area,
  ridge-length, boundedness, and unboundedness theorems.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Metric

/-! ### Planar Orthonormal Frame and Bisector Geometry Helpers -/

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def planePt (a b : ℝ) : Plane :=
  WithLp.toLp 2 ![a, b]

private lemma planePt_apply_zero (a b : ℝ) : planePt a b 0 = a := rfl

private lemma planePt_apply_one (a b : ℝ) : planePt a b 1 = b := rfl

private noncomputable def rot90 (e : Plane) : Plane :=
  planePt (-e 1) (e 0)

private lemma plane_inner_eq (p q : Plane) : ⟪p, q⟫ = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma plane_norm_sq_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma rot90_norm_eq_one {e : Plane} (he : ‖e‖ = 1) : ‖rot90 e‖ = 1 := by
  have hsq : ‖rot90 e‖ ^ 2 = 1 := by
    rw [plane_norm_sq_eq, rot90, planePt_apply_zero, planePt_apply_one]
    have h := plane_norm_sq_eq e
    rw [he, one_pow] at h
    linarith
  nlinarith [norm_nonneg (rot90 e)]

private noncomputable def planeOrthoFrame {e : Plane} (he : ‖e‖ = 1) : Plane ≃ₗᵢ[ℝ] Plane := by
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have h := plane_norm_sq_eq e
    rw [he, one_pow] at h
    exact h.symm
  refine
    { toFun := fun v ↦ v 0 • e + v 1 • rot90 e
      invFun := fun q ↦ planePt ⟪q, e⟫ ⟪q, rot90 e⟫
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [rot90, planePt] <;> ring
      map_smul' := fun c v ↦ by
        ext i; fin_cases i <;> simp [rot90, planePt] <;> ring
      left_inv := fun v ↦ by
        ext i; fin_cases i
        · change ⟪v 0 • e + v 1 • rot90 e, e⟫ = v 0
          rw [plane_inner_eq]
          change (v 0 * e 0 + v 1 * (-e 1)) * e 0 + (v 0 * e 1 + v 1 * e 0) * e 1 = v 0
          linear_combination v 0 * he2
        · change ⟪v 0 • e + v 1 • rot90 e, rot90 e⟫ = v 1
          rw [plane_inner_eq]
          change (v 0 * e 0 + v 1 * (-e 1)) * (-e 1) + (v 0 * e 1 + v 1 * e 0) * e 0 = v 1
          linear_combination v 1 * he2
      right_inv := fun q ↦ by
        ext i; fin_cases i
        · change ⟪q, e⟫ * e 0 + ⟪q, rot90 e⟫ * (-e 1) = q 0
          rw [plane_inner_eq, plane_inner_eq, rot90, planePt_apply_zero, planePt_apply_one]
          linear_combination q 0 * he2
        · change ⟪q, e⟫ * e 1 + ⟪q, rot90 e⟫ * e 0 = q 1
          rw [plane_inner_eq, plane_inner_eq, rot90, planePt_apply_zero, planePt_apply_one]
          linear_combination q 1 * he2
      norm_map' := fun v ↦ by
        change ‖v 0 • e + v 1 • rot90 e‖ = ‖v‖
        have hsq : ‖v 0 • e + v 1 • rot90 e‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [plane_norm_sq_eq, plane_norm_sq_eq]
          change (v 0 * e 0 + v 1 * (-e 1)) ^ 2 + (v 0 * e 1 + v 1 * e 0) ^ 2 =
            v 0 ^ 2 + v 1 ^ 2
          linear_combination (v 0 ^ 2 + v 1 ^ 2) * he2
        nlinarith [norm_nonneg (v 0 • e + v 1 • rot90 e), norm_nonneg v] }

private noncomputable def anchoredFrame (x : Plane) {e : Plane} (he : ‖e‖ = 1) :
    Plane ≃ᵢ Plane where
  toFun y := (planeOrthoFrame he).symm (y - x)
  invFun v := x + planeOrthoFrame he v
  left_inv y := by simp
  right_inv v := by simp
  isometry_toFun := Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map,
      sub_sub_sub_cancel_right]

private noncomputable def anchoredCoord (x : Plane) {e : Plane} (he : ‖e‖ = 1) :
    Plane ≃ᵐ ℝ × ℝ :=
  (anchoredFrame x he).toHomeomorph.toMeasurableEquiv.trans
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ))

private lemma anchoredCoord_apply (x : Plane) {e : Plane} (he : ‖e‖ = 1) (y : Plane) :
    anchoredCoord x he y = (⟪y - x, e⟫, ⟪y - x, rot90 e⟫) := rfl

private lemma anchoredCoord_symm_apply (x : Plane) {e : Plane} (he : ‖e‖ = 1) (p : ℝ × ℝ) :
    (anchoredCoord x he).symm p = x + p.1 • e + p.2 • rot90 e := by
  change x + ((WithLp.toLp 2 ![p.1, p.2]) 0 • e + (WithLp.toLp 2 ![p.1, p.2]) 1 • rot90 e) =
    x + p.1 • e + p.2 • rot90 e
  have h0 : (WithLp.toLp 2 ![p.1, p.2] : Plane) 0 = p.1 := rfl
  have h1 : (WithLp.toLp 2 ![p.1, p.2] : Plane) 1 = p.2 := rfl
  rw [h0, h1, add_assoc]

private lemma measurePreserving_anchoredCoord (x : Plane) {e : Plane} (he : ‖e‖ = 1) :
    MeasurePreserving (anchoredCoord x he) volume volume := by
  have hiso : MeasurePreserving (anchoredFrame x he) volume volume :=
    ((planeOrthoFrame he).symm.measurePreserving).comp (measurePreserving_sub_right volume x)
  have hto : MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ ↦ ℝ))
      volume volume :=
    (MeasureTheory.volume_preserving_piFinTwo fun _ ↦ ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact hto.comp hiso

private lemma mem_bisectorHalfSpace_iff_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x z y : E} :
    y ∈ bisectorHalfSpace x z ↔ 2 * ⟪y - x, z - x⟫ ≤ ‖z - x‖ ^ 2 := by
  rw [mem_bisectorHalfSpace_iff, inner_sub_left, norm_sub_sq_real, inner_sub_right x z x,
    real_inner_self_eq_norm_sq, real_inner_comm x z]
  constructor <;> intro h <;> linarith

private lemma dist_eq_dist_iff_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x z y : E} :
    dist y x = dist y z ↔ 2 * ⟪y - x, z - x⟫ = ‖z - x‖ ^ 2 := by
  rw [le_antisymm_iff, dist_le_dist_iff_mem_bisectorHalfSpace,
    dist_le_dist_iff_mem_bisectorHalfSpace, mem_bisectorHalfSpace_iff_sub,
    mem_bisectorHalfSpace_iff_sub]
  have hsq : ‖x - z‖ ^ 2 = ‖z - x‖ ^ 2 := by rw [norm_sub_rev]
  have hin : ⟪y - z, x - z⟫ = ‖z - x‖ ^ 2 - ⟪y - x, z - x⟫ := by
    rw [show y - z = (y - x) - (z - x) by abel, show x - z = -(z - x) by abel,
      inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
    ring
  rw [hsq, hin]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; exact ⟨le_of_eq h, by linarith⟩

private lemma unitVec_norm {x z : Plane} (hne : x ≠ z) :
    ‖(dist x z)⁻¹ • (z - x)‖ = 1 := by
  have hd : 0 < dist x z := dist_pos.mpr hne
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm z x,
    inv_mul_cancel₀ hd.ne']

private noncomputable def ridgeLine (x y : Plane) (t : ℝ) : Plane :=
  x + (dist x y / 2) • ((dist x y)⁻¹ • (y - x)) + t • rot90 ((dist x y)⁻¹ • (y - x))

private lemma isometry_ridgeLine (x z : Plane) (hne : x ≠ z) : Isometry (ridgeLine x z) := by
  intro t₁ t₂
  let u := (dist x z)⁻¹ • (z - x)
  have huperp : ‖rot90 u‖ = 1 := rot90_norm_eq_one (unitVec_norm hne)
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
  have hsub : ridgeLine x z t₁ - ridgeLine x z t₂ = (t₁ - t₂) • rot90 u := by
    dsimp [ridgeLine, u]
    rw [sub_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, huperp, mul_one]

private lemma mem_bisector_eq_coord {x z w : Plane} (hne : x ≠ z) :
    dist w x = dist w z ↔ ⟪w - x, (dist x z)⁻¹ • (z - x)⟫ = dist x z / 2 := by
  have hd : 0 < dist x z := dist_pos.mpr hne
  rw [dist_eq_dist_iff_sub, real_inner_smul_right, ← dist_eq_norm, dist_comm z x]
  constructor <;> intro h
  · field_simp [hd.ne'] at h ⊢; linarith
  · have h' := congrArg (· * (2 * dist x z)) h
    field_simp [hd.ne'] at h' ⊢; linarith

/-! ### Ridge Length and Compactness / Finiteness Helpers -/

section RidgeLength

/-- Any bounded closed Voronoi cell in a proper pseudometric space is compact. -/
theorem isCompact_voronoiCell_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {S : Set X} {x : X} (hb : Bornology.IsBounded (voronoiCell S x)) :
    IsCompact (voronoiCell S x) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall x
  exact (isCompact_closedBall x R).of_isClosed_subset (isClosed_voronoiCell S x) hR

/-- The intersection of two Voronoi cells is bounded whenever the first cell is bounded. -/
theorem isBounded_inter_voronoiCell_left {X : Type*} [PseudoMetricSpace X]
    (S : Set X) (x y : X) (hb : Bornology.IsBounded (voronoiCell S x)) :
    Bornology.IsBounded (voronoiCell S x ∩ voronoiCell S y) :=
  hb.subset Set.inter_subset_left

/-- Any bounded intersection of two closed Voronoi cells in a proper pseudometric space is
compact. -/
theorem isCompact_inter_voronoiCell_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {S : Set X} {x y : X} (hb : Bornology.IsBounded (voronoiCell S x ∩ voronoiCell S y)) :
    IsCompact (voronoiCell S x ∩ voronoiCell S y) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall x
  exact (isCompact_closedBall x R).of_isClosed_subset
    ((isClosed_voronoiCell S x).inter (isClosed_voronoiCell S y)) hR

/-- The one-dimensional Hausdorff length of the shared Voronoi ridge between planar sites `x`
and `y` relative to `S`:
$\ell(x, y \mid S) := \mathcal{H}^1_{\mathbb{R}}(V(x \mid S) \cap V(y \mid S))$. -/
noncomputable def voronoiRidgeLength (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell S x ∩ voronoiCell S y)

/-- Definitional unfolding of `Metric.voronoiRidgeLength`. -/
lemma voronoiRidgeLength_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    voronoiRidgeLength S x y =
      (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell S x ∩ voronoiCell S y) := by
  rfl

/-- Every planar Voronoi ridge length is nonnegative. -/
lemma voronoiRidgeLength_nonneg (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ voronoiRidgeLength S x y :=
  measureReal_nonneg

/-- Planar Voronoi ridge length is symmetric in the two sites `x` and `y`. -/
lemma voronoiRidgeLength_comm (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    voronoiRidgeLength S x y = voronoiRidgeLength S y x := by
  rw [voronoiRidgeLength_def, voronoiRidgeLength_def, Set.inter_comm]

private lemma ridge_image_eq_inter {S : Set Plane} {x y : Plane} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) :
    ridgeLine x y '' (ridgeLine x y ⁻¹' (voronoiCell S x ∩ voronoiCell S y)) =
      voronoiCell S x ∩ voronoiCell S y := by
  let u := (dist x y)⁻¹ • (y - x)
  refine Set.Subset.antisymm (Set.image_preimage_subset _ _) fun w ⟨hwx, hwy⟩ ↦ ?_
  have hdist : dist w x = dist w y :=
    le_antisymm (mem_voronoiCell_iff.1 hwx y hy) (mem_voronoiCell_iff.1 hwy x hx)
  have hc : ⟪w - x, u⟫ = dist x y / 2 := (mem_bisector_eq_coord hne).1 hdist
  have hu : ‖u‖ = 1 := unitVec_norm hne
  let v : Plane := (planeOrthoFrame hu).symm (w - x)
  have hv0 : v 0 = dist x y / 2 := by
    change ⟪w - x, u⟫ = dist x y / 2; exact hc
  have hrep : w = x + v 0 • u + v 1 • rot90 u := by
    have hinv := (planeOrthoFrame hu).apply_symm_apply (w - x)
    change v 0 • u + v 1 • rot90 u = w - x at hinv
    rw [add_assoc, hinv, add_sub_cancel]
  have hγv : ridgeLine x y (v 1) = w := by
    dsimp [ridgeLine, u]; rw [← hv0]; exact hrep.symm
  refine ⟨v 1, ?_, hγv⟩
  change ridgeLine x y (v 1) ∈ voronoiCell S x ∩ voronoiCell S y
  rw [hγv]; exact ⟨hwx, hwy⟩

private lemma hausdorffMeasure_one_voronoiCell_inter_eq_volume {S : Set Plane} {x y : Plane}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    (μH[1] : Measure Plane) (voronoiCell S x ∩ voronoiCell S y) =
      (volume : Measure ℝ) (ridgeLine x y ⁻¹' (voronoiCell S x ∩ voronoiCell S y)) := by
  have hγ : Isometry (ridgeLine x y) := isometry_ridgeLine x y hne
  rw [← ridge_image_eq_inter hx hy hne, hγ.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, hγ.injective.preimage_image]

/-- For distinct sites `x ≠ y` in `S`, if `voronoiCell S x ∩ voronoiCell S y` is bounded then its
1-dimensional Hausdorff measure is finite. -/
theorem hausdorffMeasure_one_voronoiCell_inter_lt_top_of_isBounded
    {S : Set (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hb : Bornology.IsBounded (voronoiCell S x ∩ voronoiCell S y)) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (voronoiCell S x ∩ voronoiCell S y) < ⊤ := by
  let I : Set ℝ := ridgeLine x y ⁻¹' (voronoiCell S x ∩ voronoiCell S y)
  have hγ : Isometry (ridgeLine x y) := isometry_ridgeLine x y hne
  have hI_closed : IsClosed I :=
    ((isClosed_voronoiCell S x).inter (isClosed_voronoiCell S y)).preimage hγ.continuous
  have hI_bdd : Bornology.IsBounded I := by
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hb
    refine Metric.isBounded_iff.2 ⟨C, fun a ha b hb' ↦ ?_⟩
    rw [← hγ.dist_eq]
    exact hC ha hb'
  have hI_compact : IsCompact I := by
    obtain ⟨R, hR⟩ := hI_bdd.subset_closedBall 0
    exact (isCompact_closedBall 0 R).of_isClosed_subset hI_closed hR
  rw [hausdorffMeasure_one_voronoiCell_inter_eq_volume hx hy hne]
  exact hI_compact.measure_lt_top

/-- For distinct sites `x ≠ y` in `S`, if `voronoiCell S x` is bounded then the 1-dimensional
Hausdorff measure of the shared ridge `voronoiCell S x ∩ voronoiCell S y` is finite. -/
theorem hausdorffMeasure_one_voronoiCell_inter_lt_top
    {S : Set (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y)
    (hb : Bornology.IsBounded (voronoiCell S x)) :
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))) (voronoiCell S x ∩ voronoiCell S y) < ⊤ :=
  hausdorffMeasure_one_voronoiCell_inter_lt_top_of_isBounded hx hy hne
    (isBounded_inter_voronoiCell_left S x y hb)

end RidgeLength

/-! ### SSI Hard-Core Separation Disc Containment and Strict Area Bound -/

section SSIDiscBounds

/-- If every other site $z \in S \setminus \{x\}$ lies at distance strictly greater than $2r$
from $x$, then the closed ball $\overline{B}(x, r)$ is contained in `openVoronoiCell S x`. -/
theorem closedBall_subset_openVoronoiCell_of_two_mul_lt_dist {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : X} {r : ℝ} (hsep : ∀ z ∈ S, z ≠ x → 2 * r < dist x z) :
    Metric.closedBall x r ⊆ openVoronoiCell S x := by
  intro y hy
  rw [mem_openVoronoiCell_iff]
  intro z hz hzx
  have hyx : dist y x ≤ r := Metric.mem_closedBall.1 hy
  have htri : dist x z ≤ dist y x + dist y z := by
    rw [dist_comm y x]
    exact dist_triangle x y z
  have hlt : 2 * r < dist x z := hsep z hz hzx
  linarith

/-- If every other site $z \in S \setminus \{x\}$ lies at distance strictly greater than $2r$
from $x$, then $\overline{B}(x, r) \subseteq \mathrm{voronoiCell}(S, x)$. -/
theorem closedBall_subset_voronoiCell_of_two_mul_lt_dist {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : X} {r : ℝ} (hsep : ∀ z ∈ S, z ≠ x → 2 * r < dist x z) :
    Metric.closedBall x r ⊆ voronoiCell S x :=
  (closedBall_subset_openVoronoiCell_of_two_mul_lt_dist hsep).trans
    (openVoronoiCell_subset_voronoiCell S x)

/-- Weak hard-core separation $2r \le d(x, z)$ implies closed-ball containment
$\overline{B}(x, r) \subseteq \mathrm{voronoiCell}(S, x)$. -/
theorem closedBall_subset_voronoiCell_of_two_mul_le_dist {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {x : X} {r : ℝ} (hsep : ∀ z ∈ S, z ≠ x → 2 * r ≤ dist x z) :
    Metric.closedBall x r ⊆ voronoiCell S x := by
  intro y hy
  rw [mem_voronoiCell_iff]
  intro z hz
  by_cases hzx : z = x
  · subst hzx; exact le_rfl
  · have hyx : dist y x ≤ r := Metric.mem_closedBall.1 hy
    have htri : dist x z ≤ dist y x + dist y z := by
      rw [dist_comm y x]
      exact dist_triangle x y z
    have hle : 2 * r ≤ dist x z := hsep z hz hzx
    linarith

private lemma sdiff_singleton_nonempty_of_isBounded_voronoiCell {S : Set Plane} {x : Plane}
    (hb : Bornology.IsBounded (voronoiCell S x)) : (S \ {x}).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
  have hsub : (Set.univ : Set Plane) ⊆ voronoiCell S x := by
    intro y _
    rw [mem_voronoiCell_iff]
    intro z hz
    have hzx : z = x := hne hz
    subst hzx
    exact le_rfl
  have hbuniv : Bornology.IsBounded (Set.univ : Set Plane) := hb.subset hsub
  obtain ⟨R, hR⟩ := hbuniv.subset_closedBall 0
  let p : Plane := planePt (max R 0 + 1) 0
  have hp := Metric.mem_closedBall.1 (hR (Set.mem_univ p))
  have hnorm : ‖p‖ = max R 0 + 1 := by
    have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by
      rw [plane_norm_sq_eq, planePt_apply_zero, planePt_apply_one]; ring
    nlinarith [norm_nonneg p, le_max_right R 0]
  rw [dist_zero_right, hnorm] at hp
  linarith [le_max_left R 0]

/-- A bounded closed Voronoi cell in $\mathbb{R}^2$ has finite Lebesgue measure. -/
theorem volume_voronoiCell_ne_top_of_isBounded {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} (hb : Bornology.IsBounded (voronoiCell S x)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (voronoiCell S x) ≠ ⊤ :=
  (isCompact_voronoiCell_of_isBounded hb).measure_lt_top.ne

/-- **SSI strict separation disc area bound**: if $S \subseteq \mathbb{R}^2$ is finite,
`voronoiCell S x` is bounded, $r > 0$, and every site $z \in S \setminus \{x\}$ satisfies
$2r < d(x, z)$, then $\pi r^2 < \mathrm{vol}_{\mathbb{R}}(V(x \mid S))$. -/
theorem pi_mul_sq_lt_volumeReal_voronoiCell_of_ssi {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Finite) {x : EuclideanSpace ℝ (Fin 2)}
    (hb : Bornology.IsBounded (voronoiCell S x)) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ z ∈ S, z ≠ x → 2 * r < dist x z) :
    Real.pi * r ^ 2 <
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell S x) := by
  classical
  let T : Finset Plane := hS.toFinset.erase x
  have hT_ne : T.Nonempty := by
    obtain ⟨z, hzS, hzx⟩ := sdiff_singleton_nonempty_of_isBounded_voronoiCell hb
    exact ⟨z, Finset.mem_erase.2 ⟨hzx, hS.mem_toFinset.2 hzS⟩⟩
  let dmin : ℝ := T.inf' hT_ne (fun z ↦ dist x z)
  have hdmin_gt : 2 * r < dmin := by
    obtain ⟨z₀, hz₀, hz₀_eq⟩ := T.exists_mem_eq_inf' hT_ne (fun z ↦ dist x z)
    dsimp [dmin]
    rw [hz₀_eq]
    rw [Finset.mem_erase, hS.mem_toFinset] at hz₀
    exact hsep z₀ hz₀.2 hz₀.1
  let r' : ℝ := (r + dmin / 2) / 2
  have hrr' : r < r' := by dsimp [r']; linarith
  have hr'_pos : 0 < r' := hr.trans hrr'
  have hsep' : ∀ z ∈ S, z ≠ x → 2 * r' < dist x z := fun z hzS hzx ↦ by
    have hzT : z ∈ T := Finset.mem_erase.2 ⟨hzx, hS.mem_toFinset.2 hzS⟩
    have hle : dmin ≤ dist x z := Finset.inf'_le (fun w ↦ dist x w) hzT
    dsimp [r']; linarith
  have hsub : Metric.closedBall x r' ⊆ voronoiCell S x :=
    closedBall_subset_voronoiCell_of_two_mul_lt_dist hsep'
  have hvol_ball : (volume : Measure Plane).real (Metric.closedBall x r') = Real.pi * r' ^ 2 := by
    rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two x r',
      ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr'_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]
  have hmono : (volume : Measure Plane).real (Metric.closedBall x r') ≤
      (volume : Measure Plane).real (voronoiCell S x) :=
    measureReal_mono hsub (volume_voronoiCell_ne_top_of_isBounded hb)
  have hlt_area : Real.pi * r ^ 2 < Real.pi * r' ^ 2 := by
    gcongr
  rw [hvol_ball] at hmono
  exact hlt_area.trans_le hmono

end SSIDiscBounds

/-! ### Voronoi Sectors, Sector Area Formula, and Cell Dissection -/

section VoronoiSectors

/-- The **Voronoi sector** of a site $x$ subtended by a site $z$ relative to
$S \subseteq \mathbb{R}^2$: the union of closed segments $[x, w]$ as $w$ ranges over the shared
ridge $V(x \mid S) \cap V(z \mid S)$. -/
def voronoiSector (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x z : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∃ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ w ∈ voronoiCell S x ∩ voronoiCell S z, y = x + t • (w - x)}

/-- Definitional unfolding of `Metric.voronoiSector`. -/
lemma voronoiSector_def (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x z : EuclideanSpace ℝ (Fin 2)) :
    voronoiSector S x z =
      {y | ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ w ∈ voronoiCell S x ∩ voronoiCell S z, y = x + t • (w - x)} := by
  rfl

/-- Membership characterization for `Metric.voronoiSector`. -/
@[simp, grind =]
lemma mem_voronoiSector_iff {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x z y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ voronoiSector S x z ↔
      ∃ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ w ∈ voronoiCell S x ∩ voronoiCell S z, y = x + t • (w - x) := by
  rfl

/-- Every Voronoi sector `voronoiSector S x z` is contained in the closed Voronoi cell
`voronoiCell S x`. -/
theorem voronoiSector_subset_voronoiCell (S : Set (EuclideanSpace ℝ (Fin 2)))
    (x z : EuclideanSpace ℝ (Fin 2)) :
    voronoiSector S x z ⊆ voronoiCell S x := by
  rintro y ⟨t, ht, w, ⟨hwx, _⟩, rfl⟩
  have heq : x + t • (w - x) = (1 - t) • x + t • w := by
    rw [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  exact convex_voronoiCell S x (self_mem_voronoiCell S x) hwx
    (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- Whenever `voronoiCell S x ∩ voronoiCell S z` is bounded, the sector `voronoiSector S x z` is
compact (and hence closed and measurable). -/
theorem isCompact_voronoiSector_of_isBounded {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x z : EuclideanSpace ℝ (Fin 2)}
    (hb : Bornology.IsBounded (voronoiCell S x ∩ voronoiCell S z)) :
    IsCompact (voronoiSector S x z) := by
  have himg : voronoiSector S x z =
      (fun p : ℝ × Plane ↦ x + p.1 • (p.2 - x)) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ (voronoiCell S x ∩ voronoiCell S z)) := by
    ext y
    simp only [mem_voronoiSector_iff, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨t, ht, w, hw, rfl⟩; exact ⟨t, w, ⟨ht, hw⟩, rfl⟩
    · rintro ⟨t, w, ⟨ht, hw⟩, rfl⟩; exact ⟨t, ht, w, hw, rfl⟩
  rw [himg]
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ (voronoiCell S x ∩ voronoiCell S z)) :=
    isCompact_Icc.prod (isCompact_inter_voronoiCell_of_isBounded hb)
  have hcont : Continuous (fun p : ℝ × Plane ↦ x + p.1 • (p.2 - x)) := by fun_prop
  exact hcomp.image hcont

/-- **Planar Voronoi sector area formula**: for distinct sites `x, z ∈ S` with bounded shared ridge
`voronoiCell S x ∩ voronoiCell S z`, the Lebesgue area of `voronoiSector S x z` equals
$\frac{1}{4}\ell(x, z \mid S)\,d(x, z)$. -/
theorem volumeReal_voronoiSector_eq_quarter_ridge_mul_dist
    {S : Set (EuclideanSpace ℝ (Fin 2))} {x z : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S) (hz : z ∈ S) (hne : x ≠ z)
    (hb : Bornology.IsBounded (voronoiCell S x ∩ voronoiCell S z)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiSector S x z) =
      (1 / 4 : ℝ) * voronoiRidgeLength S x z * dist x z := by
  let d : ℝ := dist x z
  have hd : 0 < d := dist_pos.mpr hne
  let c : ℝ := d / 2
  have hc : 0 < c := half_pos hd
  let u : Plane := d⁻¹ • (z - x)
  have hu : ‖u‖ = 1 := unitVec_norm hne
  let I : Set ℝ := ridgeLine x z ⁻¹' (voronoiCell S x ∩ voronoiCell S z)
  have hγ : Isometry (ridgeLine x z) := isometry_ridgeLine x z hne
  have hI_closed : IsClosed I :=
    ((isClosed_voronoiCell S x).inter (isClosed_voronoiCell S z)).preimage hγ.continuous
  have hI_meas : MeasurableSet I := hI_closed.measurableSet
  have hridge_vol : voronoiRidgeLength S x z = (volume : Measure ℝ).real I := by
    rw [voronoiRidgeLength_def, measureReal_def, measureReal_def,
      hausdorffMeasure_one_voronoiCell_inter_eq_volume hx hz hne]
  let Φ := anchoredCoord x hu
  let E_full : Set (ℝ × ℝ) := Φ.symm ⁻¹' voronoiSector S x z
  let E_open : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Set.Ioo 0 c ∧ (c / p.1) * p.2 ∈ I}
  have hE_open_meas : MeasurableSet E_open :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      (hI_meas.preimage ((measurable_const.div measurable_fst).mul measurable_snd))
  have hE_sub1 : E_open ⊆ E_full := by
    rintro ⟨s, η⟩ ⟨hs, hη⟩
    change Φ.symm (s, η) ∈ voronoiSector S x z
    rw [anchoredCoord_symm_apply, mem_voronoiSector_iff]
    refine ⟨s / c, ⟨(div_pos hs.1 hc).le, (div_le_one hc).mpr hs.2.le⟩,
      ridgeLine x z ((c / s) * η), hη, ?_⟩
    dsimp [ridgeLine, c, d, u]
    have hsne : s ≠ 0 := hs.1.ne'
    have hsmul1 : (s / (dist x z / 2)) • (dist x z / 2) • u = s • u := by
      rw [smul_smul, div_mul_cancel₀ _ hc.ne']
    have hsmul2 : (s / (dist x z / 2)) • (((dist x z / 2) / s) * η) • rot90 u = η • rot90 u := by
      rw [smul_smul]
      have hsc : (s / (dist x z / 2)) * (((dist x z / 2) / s) * η) = η := by
        calc (s / (dist x z / 2)) * (((dist x z / 2) / s) * η)
            = (s / (dist x z / 2)) * ((dist x z / 2) / s) * η := by ring
          _ = 1 * η := by rw [div_mul_div_cancel₀ hc.ne', div_self hsne]
          _ = η := one_mul η
      rw [hsc]
    have hdiff : x + (dist x z / 2) • (dist x z)⁻¹ • (z - x) +
        (dist x z / 2 / s * η) • rot90 ((dist x z)⁻¹ • (z - x)) - x =
        (dist x z / 2) • u + ((dist x z / 2) / s * η) • rot90 u := by
      dsimp [u]; abel
    rw [hdiff, smul_add, hsmul1, hsmul2, ← add_assoc]
  have hE_sub2 : E_full ⊆ E_open ∪ ({(0 : ℝ)} ×ˢ Set.univ) ∪ ({c} ×ˢ Set.univ) := by
    rintro ⟨s, η⟩ hp
    change Φ.symm (s, η) ∈ voronoiSector S x z at hp
    rw [mem_voronoiSector_iff] at hp
    rcases hp with ⟨t, ht, w, hw, hweq⟩
    have hdist : dist w x = dist w z :=
      le_antisymm (mem_voronoiCell_iff.1 hw.1 z hz) (mem_voronoiCell_iff.1 hw.2 x hx)
    have hwc : ⟪w - x, u⟫ = c := (mem_bisector_eq_coord hne).1 hdist
    let ξ : ℝ := ⟪w - x, rot90 u⟫
    have hw_rep : w = ridgeLine x z ξ := by
      have hinv := (planeOrthoFrame hu).apply_symm_apply (w - x)
      have h0 : ((planeOrthoFrame hu).symm (w - x)) 0 = c := hwc
      have h1 : ((planeOrthoFrame hu).symm (w - x)) 1 = ξ := rfl
      change ((planeOrthoFrame hu).symm (w - x)) 0 • u +
        ((planeOrthoFrame hu).symm (w - x)) 1 • rot90 u = w - x at hinv
      rw [h0, h1] at hinv
      dsimp [ridgeLine, c, d, u]
      rw [add_assoc, hinv, add_sub_cancel]
    have hξ : ξ ∈ I := by
      change ridgeLine x z ξ ∈ voronoiCell S x ∩ voronoiCell S z
      rwa [← hw_rep]
    have hcoord : (s, η) = Φ (Φ.symm (s, η)) := (Φ.apply_symm_apply (s, η)).symm
    have hcoord_w : Φ (x + t • (w - x)) = (t * c, t * ξ) := by
      rw [anchoredCoord_apply, add_sub_cancel_left, real_inner_smul_left,
        real_inner_smul_left, hwc]
    have hs_eq : s = t * c := by
      have h := congrArg Prod.fst (hcoord.trans (congrArg Φ hweq |>.trans hcoord_w))
      simpa using h
    have hη_eq : η = t * ξ := by
      have h := congrArg Prod.snd (hcoord.trans (congrArg Φ hweq |>.trans hcoord_w))
      simpa using h
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · left; right; simp [hs_eq]
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · right; simp [hs_eq]
      · left; left
        refine ⟨⟨hs_eq ▸ mul_pos ht0 hc, hs_eq ▸ mul_lt_of_lt_one_left hc ht1⟩, ?_⟩
        have ht_eq : c / s * η = ξ := by
          rw [hs_eq, hη_eq]; field_simp [hc.ne', ht0.ne']
        rwa [ht_eq]
  have hnull0 : (volume : Measure (ℝ × ℝ)) ({(0 : ℝ)} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hnullc : (volume : Measure (ℝ × ℝ)) ({c} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hvol_eq : (volume : Measure (ℝ × ℝ)) E_full = (volume : Measure (ℝ × ℝ)) E_open := by
    refine le_antisymm ?_ (measure_mono hE_sub1)
    calc (volume : Measure (ℝ × ℝ)) E_full
        ≤ (volume : Measure (ℝ × ℝ)) (E_open ∪ ({(0 : ℝ)} ×ˢ Set.univ) ∪ ({c} ×ˢ Set.univ)) :=
          measure_mono hE_sub2
      _ ≤ (volume : Measure (ℝ × ℝ)) (E_open ∪ ({(0 : ℝ)} ×ˢ Set.univ)) +
            (volume : Measure (ℝ × ℝ)) ({c} ×ˢ Set.univ) := measure_union_le _ _
      _ ≤ ((volume : Measure (ℝ × ℝ)) E_open + (volume : Measure (ℝ × ℝ)) ({(0 : ℝ)} ×ˢ Set.univ)) +
            (volume : Measure (ℝ × ℝ)) ({c} ×ˢ Set.univ) := by
          gcongr; exact measure_union_le _ _
      _ = (volume : Measure (ℝ × ℝ)) E_open := by rw [hnull0, hnullc, add_zero, add_zero]
  have hvol_sec : (volume : Measure Plane) (voronoiSector S x z) =
      (volume : Measure (ℝ × ℝ)) E_full := by
    have hmp := (measurePreserving_anchoredCoord x hu).symm
    exact (hmp.measure_preimage
      (isCompact_voronoiSector_of_isBounded hb).isClosed.measurableSet.nullMeasurableSet).symm
  have htonelli : (volume : Measure (ℝ × ℝ)) E_open =
      (∫⁻ s in Set.Ioo 0 c, ENNReal.ofReal (s / c) ∂volume) * (volume : Measure ℝ) I := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hE_open_meas]
    have hsec : ∀ s : ℝ, (volume : Measure ℝ) (Prod.mk s ⁻¹' E_open) =
        (Set.Ioo 0 c).indicator (fun s ↦ ENNReal.ofReal (s / c) * (volume : Measure ℝ) I) s := by
      intro s
      by_cases hs : s ∈ Set.Ioo 0 c
      · rw [Set.indicator_of_mem hs]
        have hpre : Prod.mk s ⁻¹' E_open = ((c / s) * ·) ⁻¹' I := by
          ext η
          simp only [Set.mem_preimage, E_open, Set.mem_ofPred_eq, hs, true_and]
        rw [hpre, Real.volume_preimage_mul_left (div_pos hc hs.1).ne', inv_div,
          abs_of_pos (div_pos hs.1 hc)]
      · rw [Set.indicator_of_notMem hs]
        have hpre : Prod.mk s ⁻¹' E_open = ∅ := by
          ext η
          simp only [Set.mem_preimage, E_open, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hs'; exact False.elim (hs hs')
        rw [hpre, measure_empty]
    simp_rw [hsec, lintegral_indicator measurableSet_Ioo]
    exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (measurable_id.div_const c))
  have hint_c : ∫⁻ s in Set.Ioo 0 c, ENNReal.ofReal (s / c) ∂volume = ENNReal.ofReal (c / 2) := by
    have hint_eq : ∫ s in Set.Ioo 0 c, s / c = c / 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hc.le,
        intervalIntegral.integral_div, integral_id]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, div_div]
      rw [sq, mul_div_mul_right _ _ hc.ne']
    have hint : IntegrableOn (fun s : ℝ ↦ s / c) (Set.Ioo 0 c) volume := by
      by_contra hnot
      have h0 : ∫ s in Set.Ioo 0 c, s / c = 0 := integral_undef hnot
      rw [hint_eq] at h0
      linarith
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 c)] fun s : ℝ ↦ s / c := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact div_nonneg hs.1.le hc.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hint_eq]
  rw [measureReal_def, hvol_sec, hvol_eq, htonelli, hint_c, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (half_pos hc).le, ← measureReal_def, ← hridge_vol]
  dsimp [c, d]
  ring

private lemma exists_pos_inner_of_isBounded_voronoiCell {S : Set Plane} {x : Plane}
    (hb : Bornology.IsBounded (voronoiCell S x)) {v : Plane} (hv : v ≠ 0) :
    ∃ z ∈ S \ {x}, 0 < ⟪v, z - x⟫ := by
  by_contra hno
  push Not at hno
  have hray : ∀ t : ℝ, 0 ≤ t → x + t • v ∈ voronoiCell S x := fun t ht ↦ by
    rw [voronoiCell_eq_biInter_bisectorHalfSpace, Set.mem_iInter₂]
    intro z hz
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [mem_bisectorHalfSpace_iff_sub, add_sub_cancel_left, real_inner_smul_left]
      have hle : ⟪v, z - x⟫ ≤ 0 := hno z ⟨hz, hzx⟩
      have hprod : 2 * (t * ⟪v, z - x⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos zero_le_two (mul_nonpos_of_nonneg_of_nonpos ht hle)
      exact hprod.trans (sq_nonneg _)
  obtain ⟨R, hR⟩ := hb.subset_closedBall x
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (max R 0 + 1) / ‖v‖
  have htpos : 0 < t := div_pos (by linarith [le_max_right R 0]) hvpos
  have hmem := Metric.mem_closedBall.1 (hR (hray t htpos.le))
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le] at hmem
  have hnorm_eq : t * ‖v‖ = max R 0 + 1 := div_mul_cancel₀ _ hvpos.ne'
  linarith [le_max_left R 0]

private lemma exists_ray_ridge_of_isBounded_voronoiCell {S : Set Plane} (hS : S.Finite)
    {x : Plane} (hb : Bornology.IsBounded (voronoiCell S x)) {v : Plane} (hv : v ≠ 0)
    {t₀ : ℝ} (hx₀ : x + t₀ • v ∈ voronoiCell S x) :
    ∃ z ∈ S \ {x}, ∃ t ≥ t₀, 0 < t ∧ x + t • v ∈ voronoiCell S x ∩ voronoiCell S z := by
  classical
  let Spos : Finset Plane := hS.toFinset.filter fun z ↦ z ≠ x ∧ 0 < ⟪v, z - x⟫
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨z, ⟨hzS, hzx⟩, hpos⟩ := exists_pos_inner_of_isBounded_voronoiCell hb hv
    exact ⟨z, Finset.mem_filter.2 ⟨hS.mem_toFinset.2 hzS, hzx, hpos⟩⟩
  let f : Plane → ℝ := fun z ↦ ‖z - x‖ ^ 2 / (2 * ⟪v, z - x⟫)
  obtain ⟨z, hzSpos, hzmin⟩ := Spos.exists_min_image f hSpos_ne
  have hz_mem := Finset.mem_filter.1 hzSpos
  have hzS : z ∈ S := hS.mem_toFinset.1 hz_mem.1
  have hzx : z ≠ x := hz_mem.2.1
  have hvin : 0 < ⟪v, z - x⟫ := hz_mem.2.2
  let t : ℝ := f z
  have ht_pos : 0 < t := by
    have hzx_pos : 0 < ‖z - x‖ := norm_sub_pos_iff.2 hzx
    exact div_pos (sq_pos_of_pos hzx_pos) (mul_pos two_pos hvin)
  have ht_ge : t₀ ≤ t := by
    have hx₀_z := (voronoiCell_eq_biInter_bisectorHalfSpace S x ▸ hx₀)
    have hmem_z : x + t₀ • v ∈ bisectorHalfSpace x z := Set.mem_iInter₂.1 hx₀_z z hzS
    rw [mem_bisectorHalfSpace_iff_sub, add_sub_cancel_left, real_inner_smul_left] at hmem_z
    exact (le_div_iff₀ (mul_pos two_pos hvin)).2 (by linarith)
  have hw_cell : x + t • v ∈ voronoiCell S x := by
    rw [voronoiCell_eq_biInter_bisectorHalfSpace, Set.mem_iInter₂]
    intro u huS
    by_cases hux : u = x
    · subst hux; simp
    · rw [mem_bisectorHalfSpace_iff_sub, add_sub_cancel_left, real_inner_smul_left]
      by_cases huin : 0 < ⟪v, u - x⟫
      · have huSpos : u ∈ Spos := Finset.mem_filter.2 ⟨hS.mem_toFinset.2 huS, hux, huin⟩
        have hle := (le_div_iff₀ (mul_pos two_pos huin)).1 (hzmin u huSpos)
        linarith
      · have hle : ⟪v, u - x⟫ ≤ 0 := not_lt.1 huin
        have hprod : 2 * (t * ⟪v, u - x⟫) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos zero_le_two (mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle)
        exact hprod.trans (sq_nonneg _)
  have hw_eq : dist (x + t • v) x = dist (x + t • v) z := by
    rw [dist_eq_dist_iff_sub, add_sub_cancel_left, real_inner_smul_left]
    dsimp [t, f]
    have hden : 2 * ⟪v, z - x⟫ ≠ 0 := (mul_pos two_pos hvin).ne'
    field_simp [hden]
  have hw_z : x + t • v ∈ voronoiCell S z := by
    rw [mem_voronoiCell_iff]
    intro u huS
    rw [← hw_eq]
    exact mem_voronoiCell_iff.1 hw_cell u huS
  exact ⟨z, ⟨hzS, hzx⟩, t, ht_ge, ht_pos, hw_cell, hw_z⟩

/-- **Voronoi sector decomposition**: for any finite site set $S \subseteq \mathbb{R}^2$ such that
`voronoiCell S x` is bounded, `voronoiCell S x` equals the union of `voronoiSector S x z` over
all other sites $z \in S \setminus \{x\}$. -/
theorem voronoiCell_eq_biUnion_voronoiSector_of_isBounded
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) {x : EuclideanSpace ℝ (Fin 2)}
    (hb : Bornology.IsBounded (voronoiCell S x)) :
    voronoiCell S x = ⋃ z ∈ S \ {x}, voronoiSector S x z := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.iUnion₂_subset fun z _ ↦
    voronoiSector_subset_voronoiCell S x z)
  rcases eq_or_ne y x with rfl | hyx
  · have hv : planePt 1 0 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Plane ↦ p 0) h0
      simp [planePt] at this
    obtain ⟨z, hz, t, _, _, hw⟩ :=
      exists_ray_ridge_of_isBounded_voronoiCell hS hb hv (t₀ := 0) (by simp)
    exact Set.mem_biUnion hz ⟨0, Set.left_mem_Icc.2 zero_le_one, y + t • planePt 1 0, hw,
      by simp⟩
  · have hv : y - x ≠ 0 := sub_ne_zero.2 hyx
    have hx₁ : x + (1 : ℝ) • (y - x) ∈ voronoiCell S x := by simpa using hy
    obtain ⟨z, hz, t, ht1, htpos, hw⟩ :=
      exists_ray_ridge_of_isBounded_voronoiCell hS hb hv hx₁
    refine Set.mem_biUnion hz ⟨t⁻¹, ⟨(inv_pos.2 htpos).le, inv_le_one_of_one_le₀ ht1⟩,
      x + t • (y - x), hw, ?_⟩
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul, add_sub_cancel]

/-- Two Voronoi sectors `voronoiSector S x z₁` and `voronoiSector S x z₂` associated with distinct
sites `z₁ ≠ z₂` in `S \ {x}` (with `x ∈ S`) intersect in a Lebesgue-null set. -/
theorem volume_inter_voronoiSector_eq_zero {S : Set (EuclideanSpace ℝ (Fin 2))}
    {x z₁ z₂ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ S) (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hx₁ : z₁ ≠ x) (hx₂ : z₂ ≠ x) (h₁₂ : z₁ ≠ z₂) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (voronoiSector S x z₁ ∩ voronoiSector S x z₂) = 0 := by
  let u₁ : Plane := z₁ - x
  let u₂ : Plane := z₂ - x
  have hu₁ : u₁ ≠ 0 := sub_ne_zero.2 hx₁
  have hu₂ : u₂ ≠ 0 := sub_ne_zero.2 hx₂
  let v₁ : Plane := (‖u₁‖ ^ 2)⁻¹ • u₁
  let v₂ : Plane := (‖u₂‖ ^ 2)⁻¹ • u₂
  let v : Plane := v₁ - v₂
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hv12 : v₁ = v₂ := sub_eq_zero.1 hv0
    have hn1 : ‖v₁‖ = ‖u₁‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), sq,
        mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₁), mul_one]
    have hn2 : ‖v₂‖ = ‖u₂‖⁻¹ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), sq,
        mul_inv, mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu₂), mul_one]
    have hnorm_eq : ‖u₁‖ = ‖u₂‖ := by
      have h := congrArg norm hv12
      rw [hn1, hn2] at h
      exact inv_inj.1 h
    have hu_eq : u₁ = u₂ := by
      have hsq_pos : ‖u₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu₁)
      have h := congrArg (‖u₁‖ ^ 2 • ·) hv12
      dsimp [v₁, v₂] at h
      rw [← hnorm_eq, smul_smul, smul_smul, mul_inv_cancel₀ hsq_pos, one_smul, one_smul] at h
      exact h
    exact h₁₂ (sub_left_inj.1 hu_eq)
  let L : AffineSubspace ℝ Plane := AffineSubspace.mk' x (ℝ ∙ v)ᗮ
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    have hmem : (x + v) ∈ L := htop.symm ▸ Set.mem_univ (x + v)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_self_eq_norm_sq] at hmem
    exact (norm_ne_zero_iff.2 hv_ne) (sq_eq_zero_iff.1 hmem)
  have hsub : voronoiSector S x z₁ ∩ voronoiSector S x z₂ ⊆ (L : Set Plane) := by
    rintro y ⟨hy₁, hy₂⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
      Submodule.mem_orthogonal_singleton_iff_inner_left]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hle_of_sec : ∀ {a b : Plane}, a ∈ S → b ∈ S → a ≠ x → b ≠ x →
          y ∈ voronoiSector S x a → ⟪y - x, (‖b - x‖ ^ 2)⁻¹ • (b - x)⟫ ≤
            ⟪y - x, (‖a - x‖ ^ 2)⁻¹ • (a - x)⟫ := fun {a b} ha hb hax _ hya ↦ by
        rcases mem_voronoiSector_iff.1 hya with ⟨t, ht, w, hw, hweq⟩
        have htpos : 0 < t := by
          refine lt_of_le_of_ne ht.1 fun ht0 ↦ hyx ?_
          rw [hweq, ← ht0, zero_smul, add_zero]
        have hwa : 2 * ⟪w - x, a - x⟫ = ‖a - x‖ ^ 2 :=
          dist_eq_dist_iff_sub.1 (le_antisymm (mem_voronoiCell_iff.1 hw.1 a ha)
            (mem_voronoiCell_iff.1 hw.2 x hx))
        have hwb : 2 * ⟪w - x, b - x⟫ ≤ ‖b - x‖ ^ 2 :=
          mem_bisectorHalfSpace_iff_sub.1
            (dist_le_dist_iff_mem_bisectorHalfSpace.1 (mem_voronoiCell_iff.1 hw.1 b hb))
        have ha_ne : ‖a - x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hax))
        have hwy : y - x = t • (w - x) := by rw [hweq, add_sub_cancel_left]
        rw [hwy, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right]
        have h1 : 2 * ⟪w - x, a - x⟫ * (‖a - x‖ ^ 2)⁻¹ = 1 := by
          rw [hwa, mul_inv_cancel₀ ha_ne]
        have h2 : 2 * ⟪w - x, b - x⟫ * (‖b - x‖ ^ 2)⁻¹ ≤ 1 := by
          rcases eq_or_lt_of_le (sq_nonneg ‖b - x‖) with hb0 | hbpos
          · rw [← hb0]; simp
          · exact (mul_inv_le_iff₀ hbpos).2 (by simpa using hwb)
        have h1' : (‖a - x‖ ^ 2)⁻¹ * ⟪w - x, a - x⟫ = 1 / 2 := by linarith
        have h2' : (‖b - x‖ ^ 2)⁻¹ * ⟪w - x, b - x⟫ ≤ 1 / 2 := by linarith
        nlinarith
      have h12 := hle_of_sec hz₁ hz₂ hx₁ hx₂ hy₁
      have h21 := hle_of_sec hz₂ hz₁ hx₂ hx₁ hy₂
      rw [inner_sub_right]
      exact sub_eq_zero.2 (le_antisymm h21 h12)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume L hL_ne_top)

/-- **Planar Voronoi cell sector-sum area formula**: for any finite site set
$S \subseteq \mathbb{R}^2$, site $x \in S$, and bounded Voronoi cell `voronoiCell S x`,
$\mathrm{vol}_{\mathbb{R}}(V(x \mid S)) =
  \sum_{z \in S \setminus \{x\}} \frac{1}{4}\ell(x, z \mid S)\,d(x, z)$. -/
theorem volumeReal_voronoiCell_eq_sum_quarter_ridge_mul_dist
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : S.Finite) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ S) (hb : Bornology.IsBounded (voronoiCell S x)) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell S x) =
      ∑ z ∈ hS.toFinset.erase x, (1 / 4 : ℝ) * voronoiRidgeLength S x z * dist x z := by
  classical
  let T : Finset Plane := hS.toFinset.erase x
  have hcov : voronoiCell S x = ⋃ z ∈ T, voronoiSector S x z := by
    rw [voronoiCell_eq_biUnion_voronoiSector_of_isBounded hS hb]
    ext y
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, T, Finset.mem_erase,
      hS.mem_toFinset, and_comm]
  have hmeas : ∀ z, MeasurableSet (voronoiSector S x z) := fun z ↦
    (isCompact_voronoiSector_of_isBounded
      (isBounded_inter_voronoiCell_left S x z hb)).isClosed.measurableSet
  have hfin : ∀ z, (volume : Measure Plane) (voronoiSector S x z) ≠ ⊤ := fun z ↦
    ((isCompact_voronoiSector_of_isBounded
      (isBounded_inter_voronoiCell_left S x z hb)).measure_lt_top).ne
  have hsum_enn : ∀ U : Finset Plane, U ⊆ T →
      (volume : Measure Plane) (⋃ z ∈ U, voronoiSector S x z) =
        ∑ z ∈ U, (volume : Measure Plane) (voronoiSector S x z) := by
    intro U
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | @insert a U ha ih =>
      intro hsub
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hU_meas : MeasurableSet (⋃ z ∈ U, voronoiSector S x z) :=
        Finset.measurableSet_biUnion U fun z _ ↦ hmeas z
      have hnull : (volume : Measure Plane)
          (voronoiSector S x a ∩ ⋃ z ∈ U, voronoiSector S x z) = 0 := by
        have hinter_eq :
            voronoiSector S x a ∩ (⋃ z ∈ U, voronoiSector S x z) =
              ⋃ z ∈ (U : Set Plane), (voronoiSector S x a ∩ voronoiSector S x z) := by
          ext p; simp
        rw [hinter_eq, measure_biUnion_null_iff U.countable_toSet]
        intro b hbU
        have haT := Finset.mem_erase.1 (hsub (Finset.mem_insert_self a U))
        have hbT := Finset.mem_erase.1 (hsub (Finset.mem_insert_of_mem hbU))
        exact volume_inter_voronoiSector_eq_zero hx (hS.mem_toFinset.1 haT.2)
          (hS.mem_toFinset.1 hbT.2) haT.1 hbT.1 (fun hab ↦ ha (hab ▸ hbU))
      have hadd := measure_union_add_inter (voronoiSector S x a) hU_meas
        (μ := (volume : Measure Plane))
      rw [hnull, add_zero] at hadd
      rw [hadd, ih (fun b hbU ↦ hsub (Finset.mem_insert_of_mem hbU))]
  rw [hcov, measureReal_def, hsum_enn T Finset.Subset.rfl,
    ENNReal.toReal_sum (fun z _ ↦ hfin z)]
  refine Finset.sum_congr rfl fun z hzT ↦ ?_
  have hz := Finset.mem_erase.1 hzT
  rw [← measureReal_def, volumeReal_voronoiSector_eq_quarter_ridge_mul_dist hx
    (hS.mem_toFinset.1 hz.2) hz.1.symm (isBounded_inter_voronoiCell_left S x z hb)]

end VoronoiSectors

/-! ### Domain-Authentic Planar Witnesses -/

section PlanarWitnesses

/-- Positive planar witness site set: the five-point unit cross
$\{0, (1, 0), (-1, 0), (0, 1), (0, -1)\}$ in $\mathbb{R}^2$. -/
noncomputable def voronoiCrossWitness : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]}

/-- Negative planar witness site set: the two-point configuration $\{0, (1, 0)\}$ in
$\mathbb{R}^2$, whose Voronoi cell at $0$ is an unbounded half-plane. -/
noncomputable def voronoiHalfPlaneWitness : Set (EuclideanSpace ℝ (Fin 2)) :=
  {0, WithLp.toLp 2 ![1, 0]}

private lemma mem_plane_box_eq_toLp_pi (a b : ℝ) :
    {y : Plane | y 0 ∈ Set.Icc (-a) a ∧ y 1 ∈ Set.Icc (-b) b} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹'
        (Set.univ.pi ![Set.Icc (-a) a, Set.Icc (-b) b]) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
    MeasurableEquiv.toLp_symm_apply]
  rfl

private lemma dist_zero_planePt (a b : ℝ) :
    dist (0 : Plane) (planePt a b) = √(a ^ 2 + b ^ 2) := by
  rw [dist_eq_norm, zero_sub, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [planePt, Real.norm_eq_abs, sq_abs]

/-- The closed Voronoi cell of `0` in `voronoiCrossWitness` is the centered unit square
$[-1/2, 1/2]^2$. -/
theorem voronoiCell_voronoiCrossWitness_zero :
    voronoiCell voronoiCrossWitness 0 =
      {y : EuclideanSpace ℝ (Fin 2) |
        y 0 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ y 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
  ext y
  rw [voronoiCell_eq_biInter_bisectorHalfSpace]
  simp only [voronoiCrossWitness, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, mem_bisectorHalfSpace_iff, plane_inner_eq, plane_norm_sq_eq,
    PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_ofPred_eq, Set.mem_Icc]
  norm_num
  constructor
  · rintro ⟨hE, hW, hN, hS⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The Voronoi cell of `0` in `voronoiCrossWitness` is bounded. -/
theorem isBounded_voronoiCell_voronoiCrossWitness_zero :
    Bornology.IsBounded (voronoiCell voronoiCrossWitness 0) := by
  rw [voronoiCell_voronoiCrossWitness_zero]
  refine Metric.isBounded_iff.2 ⟨2, fun p hp q hq ↦ ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖p - q‖ ^ 2 ≤ 2 ^ 2 := by
    rw [plane_norm_sq_eq]
    simp only [PiLp.sub_apply]
    have hp0 := Set.mem_Icc.1 hp.1
    have hp1 := Set.mem_Icc.1 hp.2
    have hq0 := Set.mem_Icc.1 hq.1
    have hq1 := Set.mem_Icc.1 hq.2
    nlinarith
  nlinarith [norm_nonneg (p - q)]

/-- The planar Lebesgue area of `voronoiCell voronoiCrossWitness 0` is `1`. -/
theorem volumeReal_voronoiCell_voronoiCrossWitness_zero :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell voronoiCrossWitness 0) = 1 := by
  rw [voronoiCell_voronoiCrossWitness_zero, mem_plane_box_eq_toLp_pi (1 / 2) (1 / 2),
    measureReal_def,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet]
  change ((Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
    (Set.univ.pi ![Set.Icc (-(1 / 2 : ℝ)) (1 / 2), Set.Icc (-(1 / 2 : ℝ)) (1 / 2)])).toReal = 1
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp [Real.volume_Icc]
  norm_num

private lemma ridge_cross_east :
    voronoiCell voronoiCrossWitness 0 ∩ voronoiCell voronoiCrossWitness (planePt 1 0) =
      {y : Plane | y 0 = 1 / 2 ∧ y 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
  ext y
  rw [Set.mem_inter_iff, voronoiCell_voronoiCrossWitness_zero]
  constructor
  · rintro ⟨⟨hy0, hy1⟩, hyE⟩
    rw [mem_voronoiCell_iff] at hyE
    have h0 : dist y (planePt 1 0) ≤ dist y 0 := hyE 0 (by simp [voronoiCrossWitness])
    rw [dist_le_dist_iff_mem_bisectorHalfSpace, mem_bisectorHalfSpace_iff, plane_inner_eq,
      plane_norm_sq_eq, plane_norm_sq_eq] at h0
    simp only [PiLp.sub_apply, PiLp.zero_apply, planePt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    norm_num at h0
    exact ⟨by linarith [hy0.2], hy1⟩
  · rintro ⟨hy0, hy1⟩
    refine ⟨⟨⟨by linarith, by linarith⟩, hy1⟩, ?_⟩
    rw [mem_voronoiCell_iff]
    intro z hz
    rw [dist_le_dist_iff_mem_bisectorHalfSpace, mem_bisectorHalfSpace_iff, plane_inner_eq,
      plane_norm_sq_eq, plane_norm_sq_eq]
    simp only [voronoiCrossWitness, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · simp only [PiLp.sub_apply, PiLp.zero_apply, planePt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hy0]; norm_num
    · simp only [PiLp.sub_apply, planePt]; norm_num
    · simp only [PiLp.sub_apply, planePt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hy0]; norm_num
    · simp only [PiLp.sub_apply, planePt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hy0]; norm_num; linarith [hy1.2]
    · simp only [PiLp.sub_apply, planePt, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, hy0]; norm_num; linarith [hy1.1]

private lemma ridgeLength_cross_east :
    voronoiRidgeLength voronoiCrossWitness 0 (WithLp.toLp 2 ![1, 0]) = 1 := by
  rw [voronoiRidgeLength_def]
  change (μH[1] : Measure Plane).real
    (voronoiCell voronoiCrossWitness 0 ∩ voronoiCell voronoiCrossWitness (planePt 1 0)) = 1
  rw [ridge_cross_east]
  let γ : ℝ → Plane := fun t ↦ planePt (1 / 2) t
  have hγ : Isometry γ := fun t₁ t₂ ↦ by
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq]
    have hsq : ‖γ t₁ - γ t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      rw [plane_norm_sq_eq, sq_abs]
      simp only [PiLp.sub_apply, γ, planePt_apply_zero, planePt_apply_one]
      ring
    have hnorm : ‖γ t₁ - γ t₂‖ = |t₁ - t₂| := by
      nlinarith [norm_nonneg (γ t₁ - γ t₂), abs_nonneg (t₁ - t₂)]
    rw [hnorm]
  have himg : γ '' Set.Icc (-(1 / 2 : ℝ)) (1 / 2) =
      {y : Plane | y 0 = 1 / 2 ∧ y 1 ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2)} := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨rfl, ht⟩
    · rintro ⟨hy0, hy1⟩
      refine ⟨y 1, hy1, ?_⟩
      ext i; fin_cases i
      · exact hy0.symm
      · rfl
  rw [← himg, measureReal_def, hγ.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Positive witness: on `voronoiCrossWitness` centered at `0`, the east ridge `(0, (1, 0))` has
length `1`, distance `1`, and sector area `1 / 4`, and for `r = 1 / 4` the SSI disc bound gives
`Real.pi * (1 / 4) ^ 2 < 1`. -/
theorem voronoiCrossWitness_positive_properties :
    voronoiRidgeLength voronoiCrossWitness 0 (WithLp.toLp 2 ![1, 0]) = 1 ∧
      dist (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) = 1 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        (voronoiSector voronoiCrossWitness 0 (WithLp.toLp 2 ![1, 0])) = 1 / 4 ∧
      Real.pi * (1 / 4 : ℝ) ^ 2 <
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (voronoiCell voronoiCrossWitness 0) := by
  have hfin : voronoiCrossWitness.Finite :=
    (((((Set.finite_singleton _).insert _).insert _).insert _).insert _)
  have h0 : (0 : Plane) ∈ voronoiCrossWitness := by simp [voronoiCrossWitness]
  have hE : WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) ∈ voronoiCrossWitness := by
    simp [voronoiCrossWitness]
  have hdist : dist (0 : Plane) (WithLp.toLp 2 ![1, 0]) = 1 := by
    change dist (0 : Plane) (planePt 1 0) = 1
    rw [dist_zero_planePt]; norm_num
  have hne : (0 : Plane) ≠ WithLp.toLp 2 ![1, 0] := by
    intro h
    rw [h, dist_self] at hdist
    norm_num at hdist
  have hsec : (volume : Measure Plane).real
      (voronoiSector voronoiCrossWitness 0 (WithLp.toLp 2 ![1, 0])) = 1 / 4 := by
    rw [volumeReal_voronoiSector_eq_quarter_ridge_mul_dist h0 hE hne
      (isBounded_inter_voronoiCell_left _ _ _ isBounded_voronoiCell_voronoiCrossWitness_zero),
      ridgeLength_cross_east, hdist]
    norm_num
  have hssi : Real.pi * (1 / 4 : ℝ) ^ 2 <
      (volume : Measure Plane).real (voronoiCell voronoiCrossWitness 0) := by
    refine pi_mul_sq_lt_volumeReal_voronoiCell_of_ssi hfin
      isBounded_voronoiCell_voronoiCrossWitness_zero (by norm_num) fun z hz hzx ↦ ?_
    simp only [voronoiCrossWitness, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hzx
    · rw [hdist]; norm_num
    · have hd1 : dist (0 : Plane) (planePt (-1) 0) = 1 := by rw [dist_zero_planePt]; norm_num
      change 2 * (1 / 4 : ℝ) < dist (0 : Plane) (planePt (-1) 0)
      rw [hd1]; norm_num
    · have hd1 : dist (0 : Plane) (planePt 0 1) = 1 := by rw [dist_zero_planePt]; norm_num
      change 2 * (1 / 4 : ℝ) < dist (0 : Plane) (planePt 0 1)
      rw [hd1]; norm_num
    · have hd1 : dist (0 : Plane) (planePt 0 (-1)) = 1 := by rw [dist_zero_planePt]; norm_num
      change 2 * (1 / 4 : ℝ) < dist (0 : Plane) (planePt 0 (-1))
      rw [hd1]; norm_num
  exact ⟨ridgeLength_cross_east, hdist, hsec, hssi⟩

/-- The closed Voronoi cell of `0` in `voronoiHalfPlaneWitness` is the half-plane
$\{y \in \mathbb{R}^2 : y_0 \le 1/2\}$. -/
theorem voronoiCell_voronoiHalfPlaneWitness_zero :
    voronoiCell voronoiHalfPlaneWitness 0 = {y : EuclideanSpace ℝ (Fin 2) | y 0 ≤ 1 / 2} := by
  ext y
  rw [voronoiCell_eq_biInter_bisectorHalfSpace]
  simp only [voronoiHalfPlaneWitness, Set.mem_iInter, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, mem_bisectorHalfSpace_iff, plane_inner_eq, plane_norm_sq_eq,
    PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_ofPred_eq]
  norm_num
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Negative witness: in the two-site configuration `voronoiHalfPlaneWitness`, the Voronoi cell of
`0` is not bounded. -/
theorem not_isBounded_voronoiCell_voronoiHalfPlaneWitness_zero :
    ¬ Bornology.IsBounded (voronoiCell voronoiHalfPlaneWitness 0) := by
  intro hb
  rw [voronoiCell_voronoiHalfPlaneWitness_zero] at hb
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  let p : Plane := planePt (-(max R 0 + 1)) 0
  have hp_mem : p ∈ {y : Plane | y 0 ≤ 1 / 2} := by
    change -(max R 0 + 1) ≤ 1 / 2
    linarith [le_max_right R 0]
  have hp_ball := Metric.mem_closedBall.1 (hR hp_mem)
  have hnorm : ‖p‖ = max R 0 + 1 := by
    have hsq : ‖p‖ ^ 2 = (max R 0 + 1) ^ 2 := by
      rw [plane_norm_sq_eq, planePt_apply_zero, planePt_apply_one]; ring
    nlinarith [norm_nonneg p, le_max_right R 0]
  rw [dist_zero_right, hnorm] at hp_ball
  linarith [le_max_left R 0]

end PlanarWitnesses

end Metric

end
