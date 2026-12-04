module

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import PaperLib.Geometry.Euclidean.SquareDiskArea.Basic
public import PaperLib.Geometry.Packing.SquarePacking.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Arbitrarily-Oriented Planar Squares and Packings

Geometry, topology, Lebesgue and Hausdorff measure formulas, dihedral symmetries, and compactness
attainment for arbitrarily-oriented squares and square packings in `EuclideanSpace ℝ (Fin 2)`,
together with the minimum container side `minSquarePackingSide` for packing `N` unit squares and
the maximum unit-square packing number `maxRectUnitSquarePacking` in open-margin rectangles.

## Main declarations

- `horizLineMap`, `vertLineMap`, `isometry_horizLineMap`, `isometry_vertLineMap`,
  `hausdorffMeasure_one_image_horizLineMap`, `hausdorffMeasure_one_image_vertLineMap`,
  `hausdorffMeasure_one_inter_horizSegment`, `hausdorffMeasure_one_inter_vertSegment`
- `rectBox`, `isClosed_rectBox`, `isCompact_rectBox`, `measurableSet_rectBox`, `convex_rectBox`,
  `rectBox_mono`, `volume_rectBox`, `volume_real_rectBox`
- `orientedSquare`, `orientedSquareOpen`, `orientedSquareCorner`, `IsOrientedSquare`,
  `interior_orientedSquare`, `closure_orientedSquareOpen`, `volume_orientedSquare`,
  `volume_real_orientedSquare`, `volume_orientedSquareOpen`, `volume_real_orientedSquareOpen`,
  `orientedSquare_eq_convexHull_corners`, `orientedSquare_add_pi_div_two`,
  `orientedSquare_add_zsmul_pi_div_two`, `orientedSquare_reflect_x`,
  `orientedSquareOpen_reflect_x`, `orientedSquare_center_eq`,
  `orientedSquare_center_mem_of_subset`, `IsOrientedSquare.exists_center_angle_Icc_pi_div_two`
- `IsOrientedSquarePackingIn`, `HasOrientedSquarePackingIn`,
  `IsOrientedSquarePackingIn.mono_set`, `IsOrientedSquarePackingIn.mono_sides`,
  `IsOrientedSquarePackingIn.smul_rectBox`, `IsOrientedSquarePackingIn.comp_injective`,
  `HasOrientedSquarePackingIn.of_hasAxisParallelSquarePacking`,
  `sum_sq_le_volume_real_of_isOrientedSquarePackingIn`,
  `card_unit_le_mul_of_hasOrientedSquarePackingIn_rectBox`
- `minSquarePackingSide`, `maxRectUnitSquarePacking`,
  `hasOrientedSquarePackingIn_minSquarePackingSide`,
  `hasOrientedSquarePackingIn_rectBox_iff_minSquarePackingSide_le`,
  `sqrt_le_minSquarePackingSide`, `minSquarePackingSide_le_ceil_sqrt`, `minSquarePackingSide_sq`,
  `exists_hasOrientedSquarePackingIn_maxRectUnitSquarePacking`,
  `maxRectUnitSquarePacking_lt_iff`, `maxRectUnitSquarePacking_swap`
- Exact evaluations: `hasOrientedSquarePackingIn_two_unit_rectBox_two`,
  `not_hasOrientedSquarePackingIn_two_unit_rectBox_lt_two`, `minSquarePackingSide_two`,
  `minSquarePackingSide_three`

## References

- Peter Brass, William Moser, and János Pach, *Research Problems in Discrete Geometry*,
  Springer New York, 2005, doi:10.1007/0-387-29929-7.
- Pertti Mattila, *Geometry of Sets and Measures in Euclidean Spaces*,
  Cambridge University Press, 1995, doi:10.1017/cbo9780511623813.
- Paul Erdős and Ronald L. Graham, *On packing squares with equal squares*,
  Journal of Combinatorial Theory, Series A 19(1) (1975), 119–123,
  doi:10.1016/0097-3165(75)90099-0.
- Erich Friedman, *Packing Unit Squares in Squares: A Survey and New Results*,
  The Electronic Journal of Combinatorics 1000 (2009), doi:10.37236/28.
- A. Meir and L. Moser, *On packing of squares and cubes*,
  Journal of Combinatorial Theory 5(2) (1968), 126–134, doi:10.1016/s0021-9800(68)80047-x.
-/

public section

open _root_.EuclideanGeometry

namespace PaperLib.EuclideanGeometry

open Filter MeasureTheory Metric Set Topology

/-! ### Isometric coordinate-line embeddings and 1D Hausdorff measure -/

section LineEmbeddings

/-- Horizontal line embedding `x ↦ (x, y₀)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def horizLineMap (y₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) := fun x ↦ planarPoint x y₀

theorem horizLineMap_def (y₀ : ℝ) : horizLineMap y₀ = fun x ↦ planarPoint x y₀ := rfl

@[grind =]
theorem horizLineMap_apply (y₀ x : ℝ) : horizLineMap y₀ x = planarPoint x y₀ := rfl

/-- Vertical line embedding `y ↦ (x₀, y)` into `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vertLineMap (x₀ : ℝ) : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ planarPoint x₀ y

theorem vertLineMap_def (x₀ : ℝ) : vertLineMap x₀ = fun y ↦ planarPoint x₀ y := rfl

@[grind =]
theorem vertLineMap_apply (x₀ y : ℝ) : vertLineMap x₀ y = planarPoint x₀ y := rfl

/-- `horizLineMap y₀` is an isometric embedding `ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_horizLineMap (y₀ : ℝ) : Isometry (horizLineMap y₀) :=
  Isometry.of_dist_eq fun x₁ x₂ ↦ by
    rw [horizLineMap_apply, horizLineMap_apply, dist_planarPoint, sub_self,
      show (x₁ - x₂) ^ 2 + 0 ^ 2 = (x₁ - x₂) ^ 2 by ring, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- `vertLineMap x₀` is an isometric embedding `ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_vertLineMap (x₀ : ℝ) : Isometry (vertLineMap x₀) :=
  Isometry.of_dist_eq fun y₁ y₂ ↦ by
    rw [vertLineMap_apply, vertLineMap_apply, dist_planarPoint, sub_self,
      show 0 ^ 2 + (y₁ - y₂) ^ 2 = (y₁ - y₂) ^ 2 by ring, Real.sqrt_sq_eq_abs, Real.dist_eq]

/-- `horizLineMap y₀` is injective. -/
theorem inj_horizLineMap (y₀ : ℝ) : Function.Injective (horizLineMap y₀) :=
  (isometry_horizLineMap y₀).injective

/-- `vertLineMap x₀` is injective. -/
theorem inj_vertLineMap (x₀ : ℝ) : Function.Injective (vertLineMap x₀) :=
  (isometry_vertLineMap x₀).injective

/-- One-dimensional Hausdorff measure of the horizontal-line image of `s ⊆ ℝ` equals `volume s`. -/
theorem hausdorffMeasure_one_image_horizLineMap (y₀ : ℝ) (s : Set ℝ) :
    μH[1] (horizLineMap y₀ '' s) = volume s := by
  rw [(isometry_horizLineMap y₀).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

/-- One-dimensional Hausdorff measure of the vertical-line image of `s ⊆ ℝ` equals `volume s`. -/
theorem hausdorffMeasure_one_image_vertLineMap (x₀ : ℝ) (s : Set ℝ) :
    μH[1] (vertLineMap x₀ '' s) = volume s := by
  rw [(isometry_vertLineMap x₀).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real]

/-- One-dimensional Hausdorff measure of the intersection of a planar set `s` with a horizontal
segment `[a, b] × {y₀}` equals the 1D Lebesgue measure of `{x ∈ [a, b] | (x, y₀) ∈ s}`. -/
theorem hausdorffMeasure_one_inter_horizSegment
    (s : Set (EuclideanSpace ℝ (Fin 2))) (y₀ a b : ℝ) :
    μH[1] (s ∩ (horizLineMap y₀ '' Set.Icc a b)) =
      volume {x ∈ Set.Icc a b | planarPoint x y₀ ∈ s} := by
  have heq : s ∩ (horizLineMap y₀ '' Set.Icc a b) =
      horizLineMap y₀ '' {x ∈ Set.Icc a b | planarPoint x y₀ ∈ s} := by
    ext p; constructor
    · rintro ⟨hp, x, hx, hxp⟩; rw [horizLineMap_apply] at hxp
      exact ⟨x, ⟨hx, hxp ▸ hp⟩, by rw [horizLineMap_apply, hxp]⟩
    · rintro ⟨x, ⟨hx, hps⟩, hxp⟩; rw [horizLineMap_apply] at hxp
      exact ⟨hxp ▸ hps, x, hx, by rw [horizLineMap_apply, hxp]⟩
  rw [heq, hausdorffMeasure_one_image_horizLineMap]

/-- One-dimensional Hausdorff measure of the intersection of a planar set `s` with a vertical
segment `{x₀} × [a, b]` equals the 1D Lebesgue measure of `{y ∈ [a, b] | (x₀, y) ∈ s}`. -/
theorem hausdorffMeasure_one_inter_vertSegment
    (s : Set (EuclideanSpace ℝ (Fin 2))) (x₀ a b : ℝ) :
    μH[1] (s ∩ (vertLineMap x₀ '' Set.Icc a b)) =
      volume {y ∈ Set.Icc a b | planarPoint x₀ y ∈ s} := by
  have heq : s ∩ (vertLineMap x₀ '' Set.Icc a b) =
      vertLineMap x₀ '' {y ∈ Set.Icc a b | planarPoint x₀ y ∈ s} := by
    ext p; constructor
    · rintro ⟨hp, y, hy, hyp⟩; rw [vertLineMap_apply] at hyp
      exact ⟨y, ⟨hy, hyp ▸ hp⟩, by rw [vertLineMap_apply, hyp]⟩
    · rintro ⟨y, ⟨hy, hps⟩, hyp⟩; rw [vertLineMap_apply] at hyp
      exact ⟨hyp ▸ hps, y, hy, by rw [vertLineMap_apply, hyp]⟩
  rw [heq, hausdorffMeasure_one_image_vertLineMap]

end LineEmbeddings

/-! ### Axis-aligned closed rectangles `[0, a] × [0, b]` -/

section RectBox

/-- The closed axis-aligned rectangle `[0, a] × [0, b]` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rectBox (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b}

theorem rectBox_def (a b : ℝ) :
    rectBox a b = {p | p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b} := rfl

@[grind =]
theorem mem_rectBox_iff {a b : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ rectBox a b ↔ p 0 ∈ Set.Icc 0 a ∧ p 1 ∈ Set.Icc 0 b := Iff.rfl

/-- `rectBox 1 1` coincides with `unitCoordSquare`. -/
theorem rectBox_one_one_eq_unitCoordSquare : rectBox 1 1 = unitCoordSquare := by
  ext p; simp [mem_rectBox_iff]

/-- `rectBox a b` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_rectBox (a b : ℝ) : IsClosed (rectBox a b) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))

/-- `rectBox a b` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_rectBox (a b : ℝ) : IsCompact (rectBox a b) := by
  have himg : rectBox a b =
      (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) '' (Set.Icc 0 a ×ˢ Set.Icc 0 b) := by
    ext p; constructor
    · exact fun hp ↦ ⟨(p 0, p 1), hp, planarPoint_eta p⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      rw [mem_rectBox_iff]; simp only [planarPoint_apply_zero, planarPoint_apply_one]
      exact ⟨hx, hy⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_planarPoint

/-- `rectBox a b` is Borel measurable. -/
theorem measurableSet_rectBox (a b : ℝ) : MeasurableSet (rectBox a b) :=
  (isClosed_rectBox a b).measurableSet

/-- `rectBox a b` is convex over `ℝ`. -/
theorem convex_rectBox (a b : ℝ) : Convex ℝ (rectBox a b) := fun x hx y hy u v hu hv huv ↦ by
  simp only [mem_rectBox_iff, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- Monotonicity of `rectBox` in both side lengths. -/
theorem rectBox_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    rectBox a₁ b₁ ⊆ rectBox a₂ b₂ :=
  fun _ hp ↦ ⟨⟨hp.1.1, hp.1.2.trans ha⟩, ⟨hp.2.1, hp.2.2.trans hb⟩⟩

/-- Exact planar Lebesgue measure of `rectBox a b`. -/
theorem volume_rectBox (a b : ℝ) :
    volume (rectBox a b) = ENNReal.ofReal a * ENNReal.ofReal b := by
  rw [rectBox_def]; simpa only [sub_zero] using volume_box 0 a 0 b

/-- Real-valued planar Lebesgue measure of `rectBox a b` for `0 ≤ a` and `0 ≤ b`. -/
theorem volume_real_rectBox {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (rectBox a b) = a * b := by
  rw [measureReal_def, volume_rectBox, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

end RectBox

/-! ### Arbitrarily-oriented planar squares -/

section OrientedSquares

/-- The closed planar square of center `c`, side length `s`, and orientation angle `θ`, defined as
the set of points `p` such that rotating `p - c` by `-θ` lands in `centeredSquare s`. -/
@[expose] noncomputable def orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | planarRot (-θ) (p - c) ∈ centeredSquare s}

theorem orientedSquare_def (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquare c s θ = {p | planarRot (-θ) (p - c) ∈ centeredSquare s} := rfl

@[grind =]
theorem mem_orientedSquare_iff {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ orientedSquare c s θ ↔ planarRot (-θ) (p - c) ∈ centeredSquare s := Iff.rfl

/-- The open planar square of center `c`, side length `s`, and orientation angle `θ`. -/
@[expose] noncomputable def orientedSquareOpen (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | (planarRot (-θ) (p - c)) 0 ∈ Set.Ioo (-s / 2) (s / 2) ∧
    (planarRot (-θ) (p - c)) 1 ∈ Set.Ioo (-s / 2) (s / 2)}

theorem orientedSquareOpen_def (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquareOpen c s θ =
      {p | (planarRot (-θ) (p - c)) 0 ∈ Set.Ioo (-s / 2) (s / 2) ∧
        (planarRot (-θ) (p - c)) 1 ∈ Set.Ioo (-s / 2) (s / 2)} := rfl

@[grind =]
theorem mem_orientedSquareOpen_iff {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ orientedSquareOpen c s θ ↔
      (planarRot (-θ) (p - c)) 0 ∈ Set.Ioo (-s / 2) (s / 2) ∧
        (planarRot (-θ) (p - c)) 1 ∈ Set.Ioo (-s / 2) (s / 2) := Iff.rfl

private noncomputable def planarCoordHomeomorph : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun q := planarPoint q.1 q.2
  left_inv := planarPoint_eta
  right_inv q := by simp
  continuous_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := continuous_planarPoint

private lemma planarCoordHomeomorph_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarCoordHomeomorph p = (p 0, p 1) := rfl

private noncomputable def orientedFrameIso (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  (IsometryEquiv.vaddConst (-c)).trans (planarRot (-θ)).toIsometryEquiv

private lemma orientedFrameIso_apply (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    orientedFrameIso c θ p = planarRot (-θ) (p - c) := by
  simp only [orientedFrameIso, IsometryEquiv.trans_apply, IsometryEquiv.vaddConst_apply,
    LinearIsometryEquiv.coe_toIsometryEquiv, vadd_eq_add, ← sub_eq_add_neg]

private lemma orientedFrameIso_symm_apply (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (q : EuclideanSpace ℝ (Fin 2)) :
    (orientedFrameIso c θ).symm q = c + planarRot θ q := by
  simp [orientedFrameIso, add_comm]

private lemma measurePreserving_orientedFrameIso (c : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    MeasurePreserving (orientedFrameIso c θ) volume volume := by
  have hv : (⇑(IsometryEquiv.vaddConst (-c)) :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = (-c + ·) := by
    ext x i; simp [vadd_eq_add, add_comm]
  have hmp_add : MeasurePreserving (IsometryEquiv.vaddConst (-c)) volume volume := by
    rw [hv]; exact measurePreserving_add_left volume (-c)
  exact (planarRot (-θ)).measurePreserving.comp hmp_add

private def centeredSquareOpen (s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Set.Ioo (-s / 2) (s / 2) ∧ q 1 ∈ Set.Ioo (-s / 2) (s / 2)}

private lemma orientedSquare_eq_preimage (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquare c s θ = orientedFrameIso c θ ⁻¹' centeredSquare s := by
  ext p; simp [mem_orientedSquare_iff, orientedFrameIso_apply]

private lemma orientedSquareOpen_eq_preimage (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquareOpen c s θ = orientedFrameIso c θ ⁻¹' centeredSquareOpen s := by
  ext p; simp [mem_orientedSquareOpen_iff, orientedFrameIso_apply, centeredSquareOpen]

/-- At angle `θ = 0`, `orientedSquare c s 0` is the axis-aligned square centered at `c`. -/
theorem orientedSquare_zero_angle (c : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    orientedSquare c s 0 =
      {p | p 0 ∈ Set.Icc (c 0 - s / 2) (c 0 + s / 2) ∧
        p 1 ∈ Set.Icc (c 1 - s / 2) (c 1 + s / 2)} := by
  ext p
  simp only [mem_orientedSquare_iff, neg_zero, planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq,
    mem_centeredSquare_iff, Set.mem_Icc, PiLp.sub_apply, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨⟨by linarith [h1], by linarith [h2]⟩, ⟨by linarith [h3], by linarith [h4]⟩⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
      ⟨⟨by linarith [h1], by linarith [h2]⟩, ⟨by linarith [h3], by linarith [h4]⟩⟩⟩

/-- The axis-aligned square `rectBox L L` equals `orientedSquare (L/2, L/2) L 0`. -/
theorem orientedSquare_rectBox_self (L : ℝ) :
    orientedSquare (planarPoint (L / 2) (L / 2)) L 0 = rectBox L L := by
  rw [orientedSquare_zero_angle, rectBox_def]
  simp only [planarPoint_apply_zero, planarPoint_apply_one, sub_self, add_halves]

/-- `orientedSquareOpen c s θ` is contained in `orientedSquare c s θ`. -/
theorem orientedSquareOpen_subset_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquareOpen c s θ ⊆ orientedSquare c s θ :=
  fun _ hp ↦ mem_orientedSquare_iff.mpr <|
    mem_centeredSquare_iff.mpr ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- `orientedSquare c s θ` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    IsClosed (orientedSquare c s θ) := by
  rw [orientedSquare_eq_preimage]
  exact (isClosed_centeredSquare s).preimage (orientedFrameIso c θ).continuous

/-- `orientedSquare c s θ` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    IsCompact (orientedSquare c s θ) := by
  have hc : IsCompact (centeredSquare s) := by
    have himg : centeredSquare s =
        (fun q : ℝ × ℝ ↦ planarPoint q.1 q.2) '' (Set.Icc (-s / 2) (s / 2) ×ˢ
          Set.Icc (-s / 2) (s / 2)) := by
      ext p
      constructor
      · intro hp
        exact ⟨(p 0, p 1), mem_centeredSquare_iff.mp hp, planarPoint_eta p⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
        rw [mem_centeredSquare_iff]
        simp only [planarPoint_apply_zero, planarPoint_apply_one]
        exact ⟨hx, hy⟩
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image continuous_planarPoint
  have himg2 : orientedSquare c s θ = (orientedFrameIso c θ).symm '' centeredSquare s := by
    rw [orientedSquare_eq_preimage, IsometryEquiv.image_symm]
  rw [himg2]
  exact hc.image (orientedFrameIso c θ).symm.continuous

/-- `orientedSquare c s θ` is Borel measurable. -/
theorem measurableSet_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    MeasurableSet (orientedSquare c s θ) :=
  (isClosed_orientedSquare c s θ).measurableSet

/-- `orientedSquare c s θ` is convex over `ℝ`. -/
theorem convex_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    Convex ℝ (orientedSquare c s θ) := by
  intro x hx y hy u v hu hv huv
  rw [mem_orientedSquare_iff, mem_centeredSquare_iff] at hx hy ⊢
  have hlin : (u • x + v • y) - c = u • (x - c) + v • (y - c) := by
    calc (u • x + v • y) - c = u • x + v • y - (u + v) • c := by rw [huv, one_smul]
      _ = u • (x - c) + v • (y - c) := by module
  rw [hlin, map_add, map_smul, map_smul]
  simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- `orientedSquareOpen c s θ` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_orientedSquareOpen (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    IsOpen (orientedSquareOpen c s θ) := by
  rw [orientedSquareOpen_eq_preimage]
  have hopen : IsOpen (centeredSquareOpen s) :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  exact hopen.preimage (orientedFrameIso c θ).continuous

/-- `orientedSquareOpen c s θ` is Borel measurable. -/
theorem measurableSet_orientedSquareOpen (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    MeasurableSet (orientedSquareOpen c s θ) :=
  (isOpen_orientedSquareOpen c s θ).measurableSet

/-- `orientedSquareOpen c s θ` is convex over `ℝ`. -/
theorem convex_orientedSquareOpen (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    Convex ℝ (orientedSquareOpen c s θ) := by
  intro x hx y hy u v hu hv huv
  rw [mem_orientedSquareOpen_iff] at hx hy ⊢
  have hlin : (u • x + v • y) - c = u • (x - c) + v • (y - c) := by
    calc (u • x + v • y) - c = u • x + v • y - (u + v) • c := by rw [huv, one_smul]
      _ = u • (x - c) + v • (y - c) := by module
  rw [hlin, map_add, map_smul, map_smul]
  simp only [Set.mem_Ioo, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  rcases hu.eq_or_lt with rfl | hupos
  · have hv1 : v = 1 := by linarith
    subst hv1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩

/-- The topological interior of `orientedSquare c s θ` is `orientedSquareOpen c s θ` for all `s`. -/
theorem interior_orientedSquare (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    interior (orientedSquare c s θ) = orientedSquareOpen c s θ := by
  let h : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (orientedFrameIso c θ).toHomeomorph.trans planarCoordHomeomorph
  have hh : ∀ p, h p = ((planarRot (-θ) (p - c)) 0, (planarRot (-θ) (p - c)) 1) := fun p ↦ by
    change planarCoordHomeomorph (orientedFrameIso c θ p) = _
    rw [orientedFrameIso_apply, planarCoordHomeomorph_apply]
  have h1 : orientedSquare c s θ =
      h ⁻¹' (Set.Icc (-s / 2) (s / 2) ×ˢ Set.Icc (-s / 2) (s / 2)) := by
    ext p
    rw [mem_orientedSquare_iff, mem_centeredSquare_iff, Set.mem_preimage, hh, Set.mem_prod]
  have h2 : orientedSquareOpen c s θ =
      h ⁻¹' (Set.Ioo (-s / 2) (s / 2) ×ˢ Set.Ioo (-s / 2) (s / 2)) := by
    ext p
    rw [mem_orientedSquareOpen_iff, Set.mem_preimage, hh, Set.mem_prod]
  rw [h1, h2, ← h.preimage_interior, interior_prod_eq, interior_Icc]

/-- For `0 < s`, the closure of `orientedSquareOpen c s θ` is `orientedSquare c s θ`. -/
theorem closure_orientedSquareOpen {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ} (hs : 0 < s) :
    closure (orientedSquareOpen c s θ) = orientedSquare c s θ := by
  let h : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    (orientedFrameIso c θ).toHomeomorph.trans planarCoordHomeomorph
  have hh : ∀ p, h p = ((planarRot (-θ) (p - c)) 0, (planarRot (-θ) (p - c)) 1) := fun p ↦ by
    change planarCoordHomeomorph (orientedFrameIso c θ p) = _
    rw [orientedFrameIso_apply, planarCoordHomeomorph_apply]
  have h1 : orientedSquare c s θ =
      h ⁻¹' (Set.Icc (-s / 2) (s / 2) ×ˢ Set.Icc (-s / 2) (s / 2)) := by
    ext p
    rw [mem_orientedSquare_iff, mem_centeredSquare_iff, Set.mem_preimage, hh, Set.mem_prod]
  have h2 : orientedSquareOpen c s θ =
      h ⁻¹' (Set.Ioo (-s / 2) (s / 2) ×ˢ Set.Ioo (-s / 2) (s / 2)) := by
    ext p
    rw [mem_orientedSquareOpen_iff, Set.mem_preimage, hh, Set.mem_prod]
  have hne : -s / 2 ≠ s / 2 := by linarith
  rw [h1, h2, ← h.preimage_closure, closure_prod_eq, closure_Ioo hne]

/-- Exact planar Lebesgue measure of `orientedSquare c s θ` for `0 ≤ s`. -/
theorem volume_orientedSquare {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ} (hs : 0 ≤ s) :
    volume (orientedSquare c s θ) = ENNReal.ofReal (s ^ 2) := by
  rw [orientedSquare_eq_preimage,
    (measurePreserving_orientedFrameIso c θ).measure_preimage
      (measurableSet_centeredSquare s).nullMeasurableSet,
    volume_centeredSquare hs]

/-- Real-valued planar Lebesgue measure of `orientedSquare c s θ` for `0 ≤ s`. -/
theorem volume_real_orientedSquare {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ} (hs : 0 ≤ s) :
    volume.real (orientedSquare c s θ) = s ^ 2 := by
  rw [measureReal_def, volume_orientedSquare hs, ENNReal.toReal_ofReal (sq_nonneg s)]

/-- Exact planar Lebesgue measure of `orientedSquareOpen c s θ` for `0 ≤ s`. -/
theorem volume_orientedSquareOpen {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ} (hs : 0 ≤ s) :
    volume (orientedSquareOpen c s θ) = ENNReal.ofReal (s ^ 2) := by
  have hopen_meas : MeasurableSet (centeredSquareOpen s) :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))).measurableSet
  have hvol_open : volume (centeredSquareOpen s) = ENNReal.ofReal (s ^ 2) := by
    have hpre : centeredSquareOpen s =
        planarMeasurableEquiv ⁻¹' (Set.Ioo (-s / 2) (s / 2) ×ˢ Set.Ioo (-s / 2) (s / 2)) := by
      ext p; simp [centeredSquareOpen]
    rw [hpre, volume_preserving_planarMeasurableEquiv.measure_preimage
        (measurableSet_Ioo.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.prod_prod, Real.volume_Ioo, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  rw [orientedSquareOpen_eq_preimage,
    (measurePreserving_orientedFrameIso c θ).measure_preimage hopen_meas.nullMeasurableSet,
    hvol_open]

/-- Real-valued planar Lebesgue measure of `orientedSquareOpen c s θ` for `0 ≤ s`. -/
theorem volume_real_orientedSquareOpen {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ} (hs : 0 ≤ s) :
    volume.real (orientedSquareOpen c s θ) = s ^ 2 := by
  rw [measureReal_def, volume_orientedSquareOpen hs, ENNReal.toReal_ofReal (sq_nonneg s)]

/-- The four corners of `orientedSquare c s θ`, obtained by rotating `squareCorner s i` by `θ` and
translating by `c`. -/
@[expose] noncomputable def orientedSquareCorner (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ)
    (i : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  c + planarRot θ (squareCorner s i)

theorem orientedSquareCorner_def (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) (i : Fin 4) :
    orientedSquareCorner c s θ i = c + planarRot θ (squareCorner s i) := rfl

/-- For `0 ≤ s`, every corner `orientedSquareCorner c s θ i` belongs to `orientedSquare c s θ`. -/
theorem orientedSquareCorner_mem_orientedSquare {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    (hs : 0 ≤ s) (i : Fin 4) :
    orientedSquareCorner c s θ i ∈ orientedSquare c s θ := by
  rw [mem_orientedSquare_iff, orientedSquareCorner_def, add_sub_cancel_left, ← planarRot_symm,
    LinearIsometryEquiv.symm_apply_apply]
  exact squareCorner_mem_centeredSquare hs i

/-- For `0 ≤ s`, `orientedSquare c s θ` equals the convex hull of its four corners. -/
theorem orientedSquare_eq_convexHull_corners {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    (hs : 0 ≤ s) :
    orientedSquare c s θ = convexHull ℝ (Set.range (orientedSquareCorner c s θ)) := by
  refine Subset.antisymm (fun p hp ↦ ?_) (convexHull_min ?_ (convex_orientedSquare c s θ))
  · set q := planarRot (-θ) (p - c)
    have hq : q ∈ centeredSquare s := hp
    rw [mem_centeredSquare_iff, Set.mem_Icc, Set.mem_Icc] at hq
    have hp_eq : p = c + planarRot θ q := by
      have h1 : planarRot θ q = p - c := by
        simpa [q, planarRot_symm] using (planarRot θ).apply_symm_apply (p - c)
      rw [h1, add_sub_cancel]
    have hmem : ∀ i : Fin 4,
        orientedSquareCorner c s θ i ∈ convexHull ℝ (Set.range (orientedSquareCorner c s θ)) :=
      fun i ↦ subset_convexHull ℝ _ (Set.mem_range_self i)
    rcases hs.eq_or_lt with rfl | hspos
    · have hq0 : q = squareCorner 0 0 := by
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, squareCorner_zero, planarPoint_apply_zero,
            planarPoint_apply_one, neg_zero, zero_div] <;> linarith
      rw [hp_eq, hq0, ← orientedSquareCorner_def]; exact hmem 0
    · set u : ℝ := (q 0 + s / 2) / s
      set v : ℝ := (q 1 + s / 2) / s
      have hu0 : 0 ≤ u := div_nonneg (by linarith) hspos.le
      have hu1 : 0 ≤ 1 - u := by linarith [(div_le_one hspos).mpr (by linarith : q 0 + s / 2 ≤ s)]
      have hv0 : 0 ≤ v := div_nonneg (by linarith) hspos.le
      have hv1 : 0 ≤ 1 - v := by linarith [(div_le_one hspos).mpr (by linarith : q 1 + s / 2 ≤ s)]
      set b₀ := (1 - u) • orientedSquareCorner c s θ 0 + u • orientedSquareCorner c s θ 3
      set b₁ := (1 - u) • orientedSquareCorner c s θ 1 + u • orientedSquareCorner c s θ 2
      have hb₀ : b₀ ∈ convexHull ℝ (Set.range (orientedSquareCorner c s θ)) :=
        (convex_convexHull ℝ _) (hmem 0) (hmem 3) hu1 hu0 (by ring)
      have hb₁ : b₁ ∈ convexHull ℝ (Set.range (orientedSquareCorner c s θ)) :=
        (convex_convexHull ℝ _) (hmem 1) (hmem 2) hu1 hu0 (by ring)
      have hcomb_q : (1 - v) • ((1 - u) • squareCorner s 0 + u • squareCorner s 3) +
          v • ((1 - u) • squareCorner s 1 + u • squareCorner s 2) = q := by
        have hsne : s ≠ 0 := hspos.ne'
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, squareCorner_zero, squareCorner_one,
            squareCorner_two, squareCorner_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planarPoint_apply_zero, planarPoint_apply_one, u, v] <;>
          field_simp [hsne] <;> ring
      have hcomb_p : (1 - v) • b₀ + v • b₁ = p := by
        rw [hp_eq, ← hcomb_q]
        simp only [b₀, b₁, orientedSquareCorner_def, map_add, map_smul]
        have h1 : (1 - v) * ((1 - u) + u) + v * ((1 - u) + u) = 1 := by ring
        calc
          (1 - v) • ((1 - u) • (c + (planarRot θ) (squareCorner s 0)) +
              u • (c + (planarRot θ) (squareCorner s 3))) +
            v • ((1 - u) • (c + (planarRot θ) (squareCorner s 1)) +
              u • (c + (planarRot θ) (squareCorner s 2)))
            = ((1 - v) * ((1 - u) + u) + v * ((1 - u) + u)) • c +
              ((1 - v) • ((1 - u) • (planarRot θ) (squareCorner s 0) +
                u • (planarRot θ) (squareCorner s 3)) +
              v • ((1 - u) • (planarRot θ) (squareCorner s 1) +
                u • (planarRot θ) (squareCorner s 2))) := by module
          _ = c + ((1 - v) • ((1 - u) • (planarRot θ) (squareCorner s 0) +
                u • (planarRot θ) (squareCorner s 3)) +
              v • ((1 - u) • (planarRot θ) (squareCorner s 1) +
                u • (planarRot θ) (squareCorner s 2))) := by rw [h1, one_smul]
      rw [← hcomb_p]
      exact (convex_convexHull ℝ _) hb₀ hb₁ hv1 hv0 (by ring)
  · rintro _ ⟨i, rfl⟩
    exact orientedSquareCorner_mem_orientedSquare hs i

/-- Quarter-turn rotational symmetry: incrementing `θ` by `π / 2` leaves `orientedSquare`
unchanged. -/
theorem orientedSquare_add_pi_div_two (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    orientedSquare c s (θ + Real.pi / 2) = orientedSquare c s θ := by
  ext p; rw [mem_orientedSquare_iff, mem_orientedSquare_iff]
  have hrot : planarRot (-(θ + Real.pi / 2)) (p - c) =
      squareSymmetry 1 (planarRot (-θ) (p - c)) := by
    rw [show -(θ + Real.pi / 2) = -(Real.pi / 2) + (-θ) by ring,
      planarRot_add, planarRot_neg, planarRot_pi_div_two, rot90LI_symm_apply]
    ext i; fin_cases i <;> simp
  rw [hrot, squareSymmetry_mem_centeredSquare_iff]

/-- Integer-multiple quarter-turn symmetry: adding `k • (π / 2)` to `θ` leaves `orientedSquare`
unchanged. -/
theorem orientedSquare_add_zsmul_pi_div_two (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) (k : ℤ) :
    orientedSquare c s (θ + k • (Real.pi / 2)) = orientedSquare c s θ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show θ + ((n : ℤ) + 1) • (Real.pi / 2) = (θ + (n : ℤ) • (Real.pi / 2)) + Real.pi / 2 by
      simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one]; ring,
      orientedSquare_add_pi_div_two, ih]
  | pred n ih =>
    rw [← orientedSquare_add_pi_div_two c s (θ + (-(n : ℤ) - 1) • (Real.pi / 2)),
      show θ + (-(n : ℤ) - 1) • (Real.pi / 2) + Real.pi / 2 = θ + (-(n : ℤ)) • (Real.pi / 2) by
        simp only [zsmul_eq_mul, Int.cast_sub, Int.cast_neg, Int.cast_one]; ring, ih]

/-- Reflecting across the vertical axis `(x, y) ↦ (-x, y)` sends `orientedSquare c s θ` to
`orientedSquare (-c_0, c_1) s (-θ)`. -/
theorem orientedSquare_reflect_x (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarPoint (-p 0) (p 1)) '' orientedSquare c s θ =
      orientedSquare (planarPoint (-c 0) (c 1)) s (-θ) := by
  have hrel : ∀ p : EuclideanSpace ℝ (Fin 2),
      planarRot (-θ) (planarPoint (-p 0) (p 1) - c) =
        squareSymmetry 6 (planarRot θ (p - planarPoint (-c 0) (c 1))) := fun p ↦ by
    ext i; fin_cases i
    · simp [Real.cos_neg, Real.sin_neg]; ring
    · simp [Real.cos_neg, Real.sin_neg]
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_orientedSquare_iff, neg_neg]
    have hq' : planarPoint (-(planarPoint (-q 0) (q 1)) 0) ((planarPoint (-q 0) (q 1)) 1) = q := by
      rw [planarPoint_apply_zero, planarPoint_apply_one, neg_neg, planarPoint_eta]
    have h1 := hrel (planarPoint (-q 0) (q 1))
    rw [hq'] at h1
    rwa [mem_orientedSquare_iff, h1, squareSymmetry_mem_centeredSquare_iff] at hq
  · intro hp
    refine ⟨planarPoint (-p 0) (p 1), ?_, by
      dsimp only; rw [planarPoint_apply_zero, planarPoint_apply_one, neg_neg, planarPoint_eta]⟩
    rw [mem_orientedSquare_iff, hrel p, squareSymmetry_mem_centeredSquare_iff]
    simpa [mem_orientedSquare_iff] using hp

/-- Reflecting across the vertical axis `(x, y) ↦ (-x, y)` sends `orientedSquareOpen c s θ` to
`orientedSquareOpen (-c_0, c_1) s (-θ)`. -/
theorem orientedSquareOpen_reflect_x (c : EuclideanSpace ℝ (Fin 2)) (s θ : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 2) ↦ planarPoint (-p 0) (p 1)) '' orientedSquareOpen c s θ =
      orientedSquareOpen (planarPoint (-c 0) (c 1)) s (-θ) := by
  let rx : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) := (squareSymmetry 6).toHomeomorph
  have hrx : (rx : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun p ↦ planarPoint (-p 0) (p 1) := by
    ext p i; fin_cases i
    · simp [rx]
    · simp [rx]
  rw [← interior_orientedSquare, ← interior_orientedSquare, ← hrx, rx.image_interior,
    hrx, orientedSquare_reflect_x]

private lemma mem_orientedSquare_symm_center {c p : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    (hp : p ∈ orientedSquare c s θ) : (2 : ℝ) • c - p ∈ orientedSquare c s θ := by
  rw [mem_orientedSquare_iff, mem_centeredSquare_iff_abs] at hp ⊢
  rw [show ((2 : ℝ) • c - p) - c = -(p - c) by module,
    map_neg, PiLp.neg_apply, PiLp.neg_apply, abs_neg, abs_neg]
  exact hp

private lemma norm_sub_center_le_of_mem_orientedSquare {c p : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    (hs : 0 ≤ s) (hp : p ∈ orientedSquare c s θ) : ‖p - c‖ ≤ s := by
  rw [mem_orientedSquare_iff, mem_centeredSquare_iff_abs] at hp
  rw [((planarRot (-θ)).norm_map (p - c)).symm]
  have hsq : ‖planarRot (-θ) (p - c)‖ ^ 2 ≤ s ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hp.1 2,
      pow_le_pow_left₀ (abs_nonneg _) hp.2 2, sq_nonneg s]
  nlinarith [norm_nonneg (planarRot (-θ) (p - c))]

/-- Uniqueness of the center of a positive-side oriented square. -/
theorem orientedSquare_center_eq {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} {s θ₁ θ₂ : ℝ}
    (hs : 0 < s) (heq : orientedSquare c₁ s θ₁ = orientedSquare c₂ s θ₂) :
    c₁ = c₂ := by
  have hc₁_mem : c₁ ∈ orientedSquare c₁ s θ₁ := by
    rw [mem_orientedSquare_iff, sub_self, map_zero, mem_centeredSquare_iff, Set.mem_Icc]
    simp only [PiLp.zero_apply]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hiter : ∀ n : ℕ, c₁ + (2 * (n : ℝ)) • (c₂ - c₁) ∈ orientedSquare c₁ s θ₁ := fun n ↦ by
    induction n with
    | zero => simpa using hc₁_mem
    | succ n ih =>
      have h1 : (2 : ℝ) • c₁ - (c₁ + (2 * (n : ℝ)) • (c₂ - c₁)) ∈ orientedSquare c₂ s θ₂ :=
        heq ▸ mem_orientedSquare_symm_center ih
      have h2 := heq.symm ▸ mem_orientedSquare_symm_center h1
      rwa [show (2 : ℝ) • c₂ - ((2 : ℝ) • c₁ - (c₁ + (2 * (n : ℝ)) • (c₂ - c₁))) =
        c₁ + (2 * ((n + 1 : ℕ) : ℝ)) • (c₂ - c₁) by push_cast; module] at h2
  by_contra hne
  have hd_pos : 0 < 2 * ‖c₂ - c₁‖ := by linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))]
  set n : ℕ := Nat.floor (s / (2 * ‖c₂ - c₁‖)) + 1
  have hn_cast : (n : ℝ) = (Nat.floor (s / (2 * ‖c₂ - c₁‖)) : ℝ) + 1 := by simp [n]
  have hbound := norm_sub_center_le_of_mem_orientedSquare hs.le (hiter n)
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)]
    at hbound
  have hgt : s < (n : ℝ) * (2 * ‖c₂ - c₁‖) :=
    (div_lt_iff₀ hd_pos).mp (hn_cast ▸ Nat.lt_floor_add_one _)
  linarith

/-- If a nonnegative-side oriented square is contained in a set `Ω`, then its center `c`
belongs to `Ω`. -/
theorem orientedSquare_center_mem_of_subset {c : EuclideanSpace ℝ (Fin 2)} {s θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : 0 ≤ s) (hsub : orientedSquare c s θ ⊆ Ω) :
    c ∈ Ω := by
  refine hsub ?_
  rw [mem_orientedSquare_iff, sub_self, map_zero, mem_centeredSquare_iff, Set.mem_Icc]
  simp only [PiLp.zero_apply]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Predicate stating that `S ⊆ ℝ²` is an arbitrarily-oriented closed square of side length `s`. -/
@[expose] def IsOrientedSquare (S : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) : Prop :=
  ∃ c θ, S = orientedSquare c s θ

theorem isOrientedSquare_def (S : Set (EuclideanSpace ℝ (Fin 2))) (s : ℝ) :
    IsOrientedSquare S s = (∃ c θ, S = orientedSquare c s θ) := rfl

@[grind =]
theorem isOrientedSquare_iff {S : Set (EuclideanSpace ℝ (Fin 2))} {s : ℝ} :
    IsOrientedSquare S s ↔ ∃ c θ, S = orientedSquare c s θ := Iff.rfl

/-- Every oriented square of side `s` admits a representation with angle `θ ∈ [0, π / 2]`. -/
theorem IsOrientedSquare.exists_center_angle_Icc_pi_div_two
    {S : Set (EuclideanSpace ℝ (Fin 2))} {s : ℝ} (h : IsOrientedSquare S s) :
    ∃ c : EuclideanSpace ℝ (Fin 2), ∃ θ ∈ Set.Icc 0 (Real.pi / 2),
      S = orientedSquare c s θ := by
  obtain ⟨c, θ₀, rfl⟩ := h
  have hp : 0 < Real.pi / 2 := by positivity
  set k : ℤ := Int.floor (θ₀ / (Real.pi / 2))
  set θ : ℝ := θ₀ - k • (Real.pi / 2)
  have hk1 : (k : ℝ) * (Real.pi / 2) ≤ θ₀ := (le_div_iff₀ hp).mp (Int.floor_le _)
  have hk2 : θ₀ < ((k : ℝ) + 1) * (Real.pi / 2) := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
  have hzsmul : k • (Real.pi / 2) = (k : ℝ) * (Real.pi / 2) := zsmul_eq_mul (Real.pi / 2) k
  have : θ = θ₀ - k • (Real.pi / 2) := rfl
  refine ⟨c, θ, ⟨by linarith, by linarith⟩, ?_⟩
  have hadd : θ + k • (Real.pi / 2) = θ₀ := sub_add_cancel θ₀ _
  rw [← hadd, orientedSquare_add_zsmul_pi_div_two]

end OrientedSquares

/-! ### Arbitrarily-oriented square packings in planar domains -/

section OrientedPackings

variable {ι κ : Type*}

/-- A placement of centers `c : ι → ℝ²` and orientation angles `θ : ι → ℝ` is an oriented square
packing of side lengths `s` inside `Ω` if every square with `0 < s i` lies in `Ω` and distinct
squares with positive side lengths have pairwise disjoint open interiors. -/
@[expose] def IsOrientedSquarePackingIn (s : ι → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : ι → EuclideanSpace ℝ (Fin 2)) (θ : ι → ℝ) : Prop :=
  (∀ i, 0 < s i → orientedSquare (c i) (s i) (θ i) ⊆ Ω) ∧
    (∀ i j, i ≠ j → 0 < s i → 0 < s j →
      Disjoint (orientedSquareOpen (c i) (s i) (θ i)) (orientedSquareOpen (c j) (s j) (θ j)))

theorem isOrientedSquarePackingIn_def (s : ι → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c : ι → EuclideanSpace ℝ (Fin 2)) (θ : ι → ℝ) :
    IsOrientedSquarePackingIn s Ω c θ =
      ((∀ i, 0 < s i → orientedSquare (c i) (s i) (θ i) ⊆ Ω) ∧
        (∀ i j, i ≠ j → 0 < s i → 0 < s j →
          Disjoint (orientedSquareOpen (c i) (s i) (θ i))
            (orientedSquareOpen (c j) (s j) (θ j)))) := rfl

@[grind =]
theorem isOrientedSquarePackingIn_iff {s : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ} :
    IsOrientedSquarePackingIn s Ω c θ ↔
      (∀ i, 0 < s i → orientedSquare (c i) (s i) (θ i) ⊆ Ω) ∧
        (∀ i j, i ≠ j → 0 < s i → 0 < s j →
          Disjoint (orientedSquareOpen (c i) (s i) (θ i))
            (orientedSquareOpen (c j) (s j) (θ j))) := Iff.rfl

/-- A family of side lengths `s` admits an arbitrarily-oriented square packing inside `Ω` if there
exist centers `c` and orientation angles `θ` forming an oriented square packing in `Ω`. -/
@[expose] def HasOrientedSquarePackingIn (s : ι → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ c θ, IsOrientedSquarePackingIn s Ω c θ

theorem hasOrientedSquarePackingIn_def (s : ι → ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2))) :
    HasOrientedSquarePackingIn s Ω = ∃ c θ, IsOrientedSquarePackingIn s Ω c θ := rfl

@[grind =]
theorem hasOrientedSquarePackingIn_iff {s : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} :
    HasOrientedSquarePackingIn s Ω ↔ ∃ c θ, IsOrientedSquarePackingIn s Ω c θ := Iff.rfl

/-- Enlarging the ambient container `Ω ⊆ Ω'` preserves an oriented square packing. -/
theorem IsOrientedSquarePackingIn.mono_set {s : ι → ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ}
    (h : IsOrientedSquarePackingIn s Ω c θ) (hΩ : Ω ⊆ Ω') :
    IsOrientedSquarePackingIn s Ω' c θ :=
  ⟨fun i hi ↦ (h.1 i hi).trans hΩ, h.2⟩

/-- Enlarging the ambient container `Ω ⊆ Ω'` preserves existence of an oriented square packing. -/
theorem HasOrientedSquarePackingIn.mono_set {s : ι → ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin 2))}
    (h : HasOrientedSquarePackingIn s Ω) (hΩ : Ω ⊆ Ω') :
    HasOrientedSquarePackingIn s Ω' :=
  let ⟨c, θ, hcθ⟩ := h; ⟨c, θ, hcθ.mono_set hΩ⟩

private lemma orientedSquare_mono_side (c : EuclideanSpace ℝ (Fin 2)) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (θ : ℝ) : orientedSquare c s₁ θ ⊆ orientedSquare c s₂ θ := by
  intro p hp
  rw [mem_orientedSquare_iff, mem_centeredSquare_iff, Set.mem_Icc, Set.mem_Icc] at hp ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma orientedSquareOpen_mono_side (c : EuclideanSpace ℝ (Fin 2)) {s₁ s₂ : ℝ}
    (hs : s₁ ≤ s₂) (θ : ℝ) : orientedSquareOpen c s₁ θ ⊆ orientedSquareOpen c s₂ θ := by
  intro p hp
  rw [mem_orientedSquareOpen_iff, Set.mem_Ioo, Set.mem_Ioo] at hp ⊢
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Shrinking side lengths coordinatewise preserves an oriented square packing at the same centers
and orientation angles. -/
theorem IsOrientedSquarePackingIn.mono_sides {s s' : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ}
    (h : IsOrientedSquarePackingIn s Ω c θ) (hs : ∀ i, s' i ≤ s i) :
    IsOrientedSquarePackingIn s' Ω c θ :=
  ⟨fun i hi ↦ (orientedSquare_mono_side (c i) (hs i) (θ i)).trans (h.1 i (hi.trans_le (hs i))),
    fun i j hij hi hj ↦ (h.2 i j hij (hi.trans_le (hs i)) (hj.trans_le (hs j))).mono
      (orientedSquareOpen_mono_side (c i) (hs i) (θ i))
      (orientedSquareOpen_mono_side (c j) (hs j) (θ j))⟩

/-- Shrinking side lengths coordinatewise preserves existence of an oriented square packing. -/
theorem HasOrientedSquarePackingIn.mono_sides {s s' : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (h : HasOrientedSquarePackingIn s Ω) (hs : ∀ i, s' i ≤ s i) :
    HasOrientedSquarePackingIn s' Ω :=
  let ⟨c, θ, hcθ⟩ := h; ⟨c, θ, hcθ.mono_sides hs⟩

/-- Nonnegative dilation of side lengths, centers, and rectangle dimensions preserves oriented
square packings in `rectBox a b`. -/
theorem IsOrientedSquarePackingIn.smul_rectBox {s : ι → ℝ} {a b k : ℝ}
    {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ}
    (hk : 0 ≤ k) (h : IsOrientedSquarePackingIn s (rectBox a b) c θ) :
    IsOrientedSquarePackingIn (fun i ↦ k * s i) (rectBox (k * a) (k * b))
      (fun i ↦ k • c i) θ := by
  rcases hk.eq_or_lt with rfl | hkpos
  · exact ⟨fun _ hi ↦ by simp at hi, fun _ _ _ hi _ ↦ by simp at hi⟩
  · have hkinv : 0 < k⁻¹ := inv_pos.mpr hkpos
    have hframe : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
        planarRot (-φ) (k⁻¹ • p - q) = k⁻¹ • planarRot (-φ) (p - k • q) := fun p q φ ↦ by
      rw [show k⁻¹ • p - q = k⁻¹ • (p - k • q) by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hkpos.ne', one_smul], map_smul]
    refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
    · have hsi : 0 < s i := pos_of_mul_pos_right hi hkpos.le
      have hscale : k⁻¹ • p ∈ orientedSquare (c i) (s i) (θ i) := by
        rw [mem_orientedSquare_iff, mem_centeredSquare_iff_abs] at hp ⊢
        rw [hframe, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
          abs_mul, abs_mul, abs_of_pos hkinv]
        exact ⟨(inv_mul_le_iff₀ hkpos).mpr (by linarith [hp.1]),
          (inv_mul_le_iff₀ hkpos).mpr (by linarith [hp.2])⟩
      have hr := h.1 i hsi hscale
      rw [mem_rectBox_iff, Set.mem_Icc, Set.mem_Icc] at hr ⊢
      simp only [PiLp.smul_apply, smul_eq_mul] at hr
      exact ⟨⟨by nlinarith, (inv_mul_le_iff₀ hkpos).mp hr.1.2⟩,
        ⟨by nlinarith, (inv_mul_le_iff₀ hkpos).mp hr.2.2⟩⟩
    · rw [Set.disjoint_left]
      intro p hpi hpj
      have hmem : ∀ m : ι, p ∈ orientedSquareOpen (k • c m) (k * s m) (θ m) →
          k⁻¹ • p ∈ orientedSquareOpen (c m) (s m) (θ m) := fun m hpm ↦ by
        rw [mem_orientedSquareOpen_iff, Set.mem_Ioo, Set.mem_Ioo] at hpm ⊢
        rw [hframe, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        exact ⟨⟨(lt_inv_mul_iff₀ hkpos).mpr (by linarith [hpm.1.1]),
            (inv_mul_lt_iff₀ hkpos).mpr (by linarith [hpm.1.2])⟩,
          ⟨(lt_inv_mul_iff₀ hkpos).mpr (by linarith [hpm.2.1]),
            (inv_mul_lt_iff₀ hkpos).mpr (by linarith [hpm.2.2])⟩⟩
      exact Set.disjoint_left.mp
        (h.2 i j hij (pos_of_mul_pos_right hi hkpos.le) (pos_of_mul_pos_right hj hkpos.le))
        (hmem i hpi) (hmem j hpj)

/-- Nonnegative dilation preserves existence of an oriented square packing in `rectBox a b`. -/
theorem HasOrientedSquarePackingIn.smul_rectBox {s : ι → ℝ} {a b k : ℝ}
    (hk : 0 ≤ k) (h : HasOrientedSquarePackingIn s (rectBox a b)) :
    HasOrientedSquarePackingIn (fun i ↦ k * s i) (rectBox (k * a) (k * b)) :=
  let ⟨c, θ, hcθ⟩ := h; ⟨fun i ↦ k • c i, θ, hcθ.smul_rectBox hk⟩

/-- Reindexing an oriented square packing along an injective map preserves the packing. -/
theorem IsOrientedSquarePackingIn.comp_injective {s : ι → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ}
    (h : IsOrientedSquarePackingIn s Ω c θ) {f : κ → ι} (hf : Function.Injective f) :
    IsOrientedSquarePackingIn (s ∘ f) Ω (c ∘ f) (θ ∘ f) :=
  ⟨fun i hi ↦ h.1 (f i) hi, fun i j hij hi hj ↦ h.2 (f i) (f j) (hf.ne hij) hi hj⟩

/-- Reindexing along an injective map preserves existence of an oriented square packing. -/
theorem HasOrientedSquarePackingIn.comp_injective {s : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (h : HasOrientedSquarePackingIn s Ω) {f : κ → ι} (hf : Function.Injective f) :
    HasOrientedSquarePackingIn (s ∘ f) Ω :=
  let ⟨c, θ, hcθ⟩ := h; ⟨c ∘ f, θ ∘ f, hcθ.comp_injective hf⟩

/-- Every axis-parallel square packing in `[0, L]^2` induces an oriented square packing in
`rectBox L L` with angle `0`. -/
theorem IsAxisParallelSquarePacking.isOrientedSquarePackingIn {s : ι → ℝ} {L : ℝ} {x y : ι → ℝ}
    (h : IsAxisParallelSquarePacking s L x y) :
    IsOrientedSquarePackingIn s (rectBox L L)
      (fun i ↦ planarPoint (x i + s i / 2) (y i + s i / 2)) (fun _ ↦ 0) := by
  obtain ⟨hcont, hdisj⟩ := (isAxisParallelSquarePacking_iff_Icc_disjoint_Ioo h.1).mp h
  refine ⟨fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · rw [orientedSquare_zero_angle] at hp
    simp only [Set.mem_ofPred_eq, planarPoint_apply_zero, planarPoint_apply_one,
      add_sub_cancel_right, show x i + s i / 2 + s i / 2 = x i + s i by ring,
      show y i + s i / 2 + s i / 2 = y i + s i by ring] at hp
    exact hcont i hi (show (p 0, p 1) ∈ _ from hp)
  · rw [Set.disjoint_left]
    intro p hpi hpj
    rw [mem_orientedSquareOpen_iff] at hpi hpj
    simp only [neg_zero, planarRot_zero, LinearIsometryEquiv.coe_refl, id_eq, PiLp.sub_apply,
      planarPoint_apply_zero, planarPoint_apply_one, Set.mem_Ioo] at hpi hpj
    have hp1 : (p 0, p 1) ∈ Set.Ioo (x i) (x i + s i) ×ˢ Set.Ioo (y i) (y i + s i) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp2 : (p 0, p 1) ∈ Set.Ioo (x j) (x j + s j) ×ˢ Set.Ioo (y j) (y j + s j) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact Set.disjoint_left.mp (hdisj i j hij hi hj) hp1 hp2

/-- Existence of an axis-parallel square packing in `[0, L]^2` implies existence of an oriented
square packing in `rectBox L L`. -/
theorem HasOrientedSquarePackingIn.of_hasAxisParallelSquarePacking {s : ι → ℝ} {L : ℝ}
    (h : HasAxisParallelSquarePacking s L) :
    HasOrientedSquarePackingIn s (rectBox L L) :=
  let ⟨_, _, hxy⟩ := h; ⟨_, _, hxy.isOrientedSquarePackingIn⟩

/-- Finite area bound: for any oriented square packing of `s` inside a finite-volume planar set `Ω`
and any finite index set `F` with `0 ≤ s i` on `F`, `∑ i ∈ F, (s i) ^ 2 ≤ volume.real Ω`. -/
theorem sum_sq_le_volume_real_of_isOrientedSquarePackingIn {s : ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {c : ι → EuclideanSpace ℝ (Fin 2)} {θ : ι → ℝ}
    (h : IsOrientedSquarePackingIn s Ω c θ) (hΩ : volume Ω ≠ ⊤)
    (F : Finset ι) (hs : ∀ i ∈ F, 0 ≤ s i) :
    ∑ i ∈ F, (s i) ^ 2 ≤ volume.real Ω := by
  classical
  let Fpos : Finset ι := F.filter fun i ↦ 0 < s i
  have hsum_eq : ∑ i ∈ F, (s i) ^ 2 = ∑ i ∈ Fpos, (s i) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun i ↦ 0 < s i)]
    have hzero : ∑ i ∈ F.filter (fun i ↦ ¬ 0 < s i), (s i) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [le_antisymm (not_lt.mp hi.2) (hs i hi.1)]
    rw [hzero, add_zero]
  have hdisj : Set.PairwiseDisjoint (Fpos : Set ι)
      (fun i ↦ orientedSquareOpen (c i) (s i) (θ i)) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_filter] at hi hj
    exact h.2 i j hij hi.2 hj.2
  have hsub : (⋃ i ∈ Fpos, orientedSquareOpen (c i) (s i) (θ i)) ⊆ Ω := by
    refine Set.iUnion₂_subset fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    exact (orientedSquareOpen_subset_orientedSquare _ _ _).trans (h.1 i hi.2)
  have henn : ENNReal.ofReal (∑ i ∈ Fpos, (s i) ^ 2) ≤ volume Ω := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    calc
      ∑ i ∈ Fpos, ENNReal.ofReal ((s i) ^ 2)
          = ∑ i ∈ Fpos, volume (orientedSquareOpen (c i) (s i) (θ i)) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter] at hi
            exact (volume_orientedSquareOpen hi.2.le).symm
      _ = volume (⋃ i ∈ Fpos, orientedSquareOpen (c i) (s i) (θ i)) :=
            (measure_biUnion_finset hdisj
              fun i _ ↦ measurableSet_orientedSquareOpen _ _ _).symm
      _ ≤ volume Ω := measure_mono hsub
  have hreal := ENNReal.toReal_mono hΩ henn
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← hsum_eq,
    ← measureReal_def] at hreal

/-- Area upper bound on the number of unit squares packed in `rectBox a b` for `0 ≤ a`, `0 ≤ b`. -/
theorem card_unit_le_mul_of_hasOrientedSquarePackingIn_rectBox [Fintype ι] {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : HasOrientedSquarePackingIn (fun _ : ι ↦ (1 : ℝ)) (rectBox a b)) :
    (Fintype.card ι : ℝ) ≤ a * b := by
  obtain ⟨c, θ, hcθ⟩ := h
  have hfin : volume (rectBox a b) ≠ ⊤ := by
    rw [volume_rectBox]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hbound := sum_sq_le_volume_real_of_isOrientedSquarePackingIn hcθ hfin Finset.univ
    fun _ _ ↦ zero_le_one
  simpa [volume_real_rectBox ha hb] using hbound

end OrientedPackings

/-! ### Minimum square-packing side and maximum rectangle unit-square packing number -/

section OptimalSideAndRectPacking

/-- Minimum side length `L ≥ 0` such that `N` unit squares admit an arbitrarily-oriented square
packing inside `rectBox L L`. -/
@[expose] noncomputable def minSquarePackingSide (N : ℕ) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ)) (rectBox L L)}

theorem minSquarePackingSide_def (N : ℕ) :
    minSquarePackingSide N =
      sInf {L : ℝ | 0 ≤ L ∧ HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ)) (rectBox L L)} :=
  rfl

/-- Maximum number `M` of unit squares admitting an arbitrarily-oriented square packing inside a
strictly smaller closed subrectangle `rectBox a' b'` with `0 < a' < a` and `0 < b' < b`. -/
@[expose] noncomputable def maxRectUnitSquarePacking (a b : ℝ) : ℕ :=
  sSup {M : ℕ | ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
    HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b')}

theorem maxRectUnitSquarePacking_def (a b : ℝ) :
    maxRectUnitSquarePacking a b =
      sSup {M : ℕ | ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
        HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b')} := rfl

private lemma hasOrientedSquarePackingIn_grid (m : ℕ) :
    HasOrientedSquarePackingIn (fun _ : Fin (m ^ 2) ↦ (1 : ℝ)) (rectBox (m : ℝ) (m : ℝ)) := by
  refine HasOrientedSquarePackingIn.of_hasAxisParallelSquarePacking
    ⟨fun i ↦ ((i.1 % m : ℕ) : ℝ), fun i ↦ ((i.1 / m : ℕ) : ℝ), Nat.cast_nonneg m, ?_, ?_⟩
  · intro i _
    dsimp only
    have hi : i.1 < m * m := by simpa [sq] using i.2
    have hm_pos : 0 < m := by
      by_contra hm0
      simp [Nat.eq_zero_of_not_pos hm0] at hi
    have hmod : i.1 % m + 1 ≤ m := Nat.succ_le_of_lt (Nat.mod_lt i.1 hm_pos)
    have hdiv : i.1 / m + 1 ≤ m := Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul hm_pos).mpr hi)
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hmod, Nat.cast_nonneg _, by exact_mod_cast hdiv⟩
  · intro i j hij _ _
    dsimp only
    have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    by_cases hmod_eq : i.1 % m = j.1 % m
    · have hdiv_ne : i.1 / m ≠ j.1 / m := fun hdiv_eq ↦ hne <| by
        rw [← Nat.div_add_mod i.1 m, ← Nat.div_add_mod j.1 m, hdiv_eq, hmod_eq]
      rcases lt_or_gt_of_ne hdiv_ne with hlt | hgt
      · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast (Nat.succ_le_of_lt hlt : i.1 / m + 1 ≤ _))))
      · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast (Nat.succ_le_of_lt hgt : j.1 / m + 1 ≤ _))))
    · rcases lt_or_gt_of_ne hmod_eq with hlt | hgt
      · exact Or.inl (by exact_mod_cast (Nat.succ_le_of_lt hlt : i.1 % m + 1 ≤ _))
      · exact Or.inr (Or.inl (by exact_mod_cast (Nat.succ_le_of_lt hgt : j.1 % m + 1 ≤ _)))

private lemma feasible_minSquarePackingSide_nonempty (N : ℕ) :
    {L : ℝ | 0 ≤ L ∧ HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ)) (rectBox L L)}.Nonempty :=
  ⟨Real.sqrt (2 * ∑ _ : Fin N, (1 : ℝ) ^ 2), Real.sqrt_nonneg _,
    HasOrientedSquarePackingIn.of_hasAxisParallelSquarePacking
      (exists_isAxisParallelSquarePacking_moonMoser_fin fun _ ↦ zero_le_one)⟩

/-- `minSquarePackingSide N` is always nonnegative. -/
theorem minSquarePackingSide_nonneg (N : ℕ) : 0 ≤ minSquarePackingSide N :=
  Real.sInf_nonneg fun _ h ↦ h.1

/-- Every nonnegative feasible container side `L` is an upper bound for `minSquarePackingSide N`. -/
theorem minSquarePackingSide_le_of_hasPacking {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (h : HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ)) (rectBox L L)) :
    minSquarePackingSide N ≤ L :=
  csInf_le ⟨0, fun _ h' ↦ h'.1⟩ ⟨hL, h⟩

private lemma continuous_planarRot_frame_coord (p : EuclideanSpace ℝ (Fin 2)) (d : Fin 2) :
    Continuous (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (planarRot (-q.2) (p - q.1)) d) := by
  fin_cases d
  · simp only [Fin.zero_eta, planarRot_apply_zero, PiLp.sub_apply]; fun_prop
  · simp only [Fin.mk_one, planarRot_apply_one, PiLp.sub_apply]; fun_prop

private lemma isClosed_orientedContainment {N : ℕ} (i : Fin N) :
    IsClosed {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
      orientedSquare (x.2.1 i) 1 (x.2.2 i) ⊆ rectBox x.1 x.1} := by
  have heq : {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
        orientedSquare (x.2.1 i) 1 (x.2.2 i) ⊆ rectBox x.1 x.1} =
      ⋂ k : Fin 4, {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
        0 ≤ (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 0 ∧
        (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 0 ≤ x.1 ∧
        0 ≤ (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 1 ∧
        (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 1 ≤ x.1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hsub k
      have hk := hsub (orientedSquareCorner_mem_orientedSquare zero_le_one k)
      rw [mem_rectBox_iff, Set.mem_Icc, Set.mem_Icc] at hk
      exact ⟨hk.1.1, hk.1.2, hk.2.1, hk.2.2⟩
    · intro hall
      rw [orientedSquare_eq_convexHull_corners zero_le_one]
      refine convexHull_min ?_ (convex_rectBox x.1 x.1)
      rintro _ ⟨k, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := hall k
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
  rw [heq]
  refine isClosed_iInter fun k ↦ ?_
  have hci_map : Continuous (fun x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) ↦
      x.2.1 i) := (continuous_apply i).comp (continuous_fst.comp continuous_snd)
  have hθi : Continuous (fun x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) ↦
      x.2.2 i) := (continuous_apply i).comp (continuous_snd.comp continuous_snd)
  have hc0 : Continuous (fun x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) ↦
      (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 0) := by
    simp only [orientedSquareCorner_def, PiLp.add_apply, planarRot_apply_zero]
    have hci := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp hci_map
    exact hci.add (((Real.continuous_cos.comp hθi).mul continuous_const).sub
      ((Real.continuous_sin.comp hθi).mul continuous_const))
  have hc1 : Continuous (fun x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) ↦
      (orientedSquareCorner (x.2.1 i) 1 (x.2.2 i) k) 1) := by
    simp only [orientedSquareCorner_def, PiLp.add_apply, planarRot_apply_one]
    have hci := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp hci_map
    exact hci.add (((Real.continuous_sin.comp hθi).mul continuous_const).add
      ((Real.continuous_cos.comp hθi).mul continuous_const))
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le hc0 continuous_fst).inter
      ((isClosed_le continuous_const hc1).inter (isClosed_le hc1 continuous_fst)))

private lemma isClosed_orientedDisjoint {N : ℕ} (i j : Fin N) :
    IsClosed {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
      Disjoint (orientedSquareOpen (x.2.1 i) 1 (x.2.2 i))
        (orientedSquareOpen (x.2.1 j) 1 (x.2.2 j))} := by
  rw [← isOpen_compl_iff]
  have hcompl : {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
        Disjoint (orientedSquareOpen (x.2.1 i) 1 (x.2.2 i))
          (orientedSquareOpen (x.2.1 j) 1 (x.2.2 j))}ᶜ =
      ⋃ p : EuclideanSpace ℝ (Fin 2),
        {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
          p ∈ orientedSquareOpen (x.2.1 i) 1 (x.2.2 i) ∧
            p ∈ orientedSquareOpen (x.2.1 j) 1 (x.2.2 j)} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.not_disjoint_iff, Set.mem_iUnion]
  rw [hcompl]
  refine isOpen_iUnion fun p ↦ ?_
  have hmem_open : ∀ m : Fin N, IsOpen
      {x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) |
        p ∈ orientedSquareOpen (x.2.1 m) 1 (x.2.2 m)} := fun m ↦ by
    have hproj : Continuous (fun x : ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) ↦
        (x.2.1 m, x.2.2 m)) :=
      ((continuous_apply m).comp (continuous_fst.comp continuous_snd)).prodMk
        ((continuous_apply m).comp (continuous_snd.comp continuous_snd))
    exact (isOpen_Ioo.preimage ((continuous_planarRot_frame_coord p 0).comp hproj)).inter
      (isOpen_Ioo.preimage ((continuous_planarRot_frame_coord p 1).comp hproj))
  exact (hmem_open i).inter (hmem_open j)

private lemma mem_of_mapClusterPt {α β : Type*} [TopologicalSpace β]
    {f : α → β} {l : Filter α} {b : β} {S : Set β}
    (hcl : MapClusterPt b l f) (hS : IsClosed S) (hev : ∀ᶠ n in l, f n ∈ S) : b ∈ S := by
  rw [← hS.closure_eq, mem_closure_iff_clusterPt]
  exact ClusterPt.mono hcl (Filter.tendsto_principal.mpr hev)

/-- Compactness attainment: for every `N : ℕ`, `N` unit squares admit an oriented square packing
inside `rectBox (minSquarePackingSide N) (minSquarePackingSide N)`. -/
theorem hasOrientedSquarePackingIn_minSquarePackingSide (N : ℕ) :
    HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ))
      (rectBox (minSquarePackingSide N) (minSquarePackingSide N)) := by
  classical
  set Lstar : ℝ := minSquarePackingSide N
  set B : ℝ := Lstar + 1
  have hB_def : B = Lstar + 1 := rfl
  have hinv_le : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := fun n ↦
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hex : ∀ n : ℕ, ∃ (c : Fin N → EuclideanSpace ℝ (Fin 2)) (θ : Fin N → ℝ),
      IsOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ))
        (rectBox (Lstar + 1 / (n + 1 : ℝ)) (Lstar + 1 / (n + 1 : ℝ))) c θ ∧
      (∀ i, c i ∈ rectBox B B) ∧ (∀ i, θ i ∈ Set.Icc 0 (Real.pi / 2)) := fun n ↦ by
    have hlt : Lstar < Lstar + 1 / (n + 1 : ℝ) := by
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    obtain ⟨L', ⟨_, c₀, θ₀, hcθ₀⟩, hL'lt⟩ :=
      exists_lt_of_csInf_lt (feasible_minSquarePackingSide_nonempty N) hlt
    have hLn_le_B : Lstar + 1 / (n + 1 : ℝ) ≤ B := by linarith [hinv_le n]
    have hcθ₁ := hcθ₀.mono_set (rectBox_mono hL'lt.le hL'lt.le)
    have hred : ∀ i : Fin N, ∃ θ' ∈ Set.Icc 0 (Real.pi / 2),
        orientedSquare (c₀ i) 1 (θ₀ i) = orientedSquare (c₀ i) 1 θ' := fun i ↦ by
      obtain ⟨c', θ', hθ'mem, heq⟩ :=
        (IsOrientedSquare.exists_center_angle_Icc_pi_div_two ⟨c₀ i, θ₀ i, rfl⟩)
      exact ⟨θ', hθ'mem, (orientedSquare_center_eq zero_lt_one heq) ▸ heq⟩
    let θ₁ : Fin N → ℝ := fun i ↦ (hred i).choose
    have hsq_eq : ∀ i, orientedSquare (c₀ i) 1 (θ₁ i) = orientedSquare (c₀ i) 1 (θ₀ i) :=
      fun i ↦ (hred i).choose_spec.2.symm
    have hop_eq : ∀ i, orientedSquareOpen (c₀ i) 1 (θ₁ i) = orientedSquareOpen (c₀ i) 1 (θ₀ i) :=
      fun i ↦ by rw [← interior_orientedSquare, ← interior_orientedSquare, hsq_eq i]
    refine ⟨c₀, θ₁, ⟨fun i hi ↦ (hsq_eq i).trans_subset (hcθ₁.1 i hi),
      fun i j hij hi hj ↦ by rw [hop_eq i, hop_eq j]; exact hcθ₁.2 i j hij hi hj⟩,
      fun i ↦ rectBox_mono hLn_le_B hLn_le_B (orientedSquare_center_mem_of_subset zero_le_one
        (hcθ₁.1 i zero_lt_one)),
      fun i ↦ (hred i).choose_spec.1⟩
  let q : ℕ → ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ) :=
    fun n ↦ (Lstar + 1 / (n + 1 : ℝ), (hex n).choose, (hex n).choose_spec.choose)
  let K : Set (ℝ × (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → ℝ)) :=
    Set.Icc Lstar B ×ˢ
      ((Set.pi Set.univ fun _ : Fin N ↦ rectBox B B) ×ˢ
        (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) (Real.pi / 2)))
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_univ_pi fun _ ↦ isCompact_rectBox B B).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hqK : Filter.map q atTop ≤ 𝓟 K := Filter.tendsto_principal.mpr <|
    Eventually.of_forall fun n : ℕ ↦ by
      have hqn1 : (q n).1 = Lstar + 1 / ((n : ℝ) + 1) := rfl
      refine ⟨⟨?_, ?_⟩,
        fun i _ ↦ (hex n).choose_spec.choose_spec.2.1 i,
        fun i _ ↦ (hex n).choose_spec.choose_spec.2.2 i⟩
      · rw [hqn1]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      · rw [hqn1, hB_def]; linarith [hinv_le n]
  obtain ⟨⟨Llim, c, θ⟩, _, hcl⟩ := hK.exists_mapClusterPt hqK
  have hL_tendsto : Tendsto (fun n : ℕ ↦ Lstar + 1 / ((n : ℝ) + 1)) atTop (𝓝 Lstar) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hL_eq : Llim = Lstar :=
    eq_of_nhds_neBot ((hcl.map continuous_fst.continuousAt tendsto_map).mono hL_tendsto)
  subst hL_eq
  exact ⟨c, θ,
    fun i _ ↦ mem_of_mapClusterPt hcl (isClosed_orientedContainment i)
      (Eventually.of_forall fun n ↦ (hex n).choose_spec.choose_spec.1.1 i zero_lt_one),
    fun i j hij _ _ ↦ mem_of_mapClusterPt hcl (isClosed_orientedDisjoint i j)
      (Eventually.of_forall fun n ↦ (hex n).choose_spec.choose_spec.1.2 i j hij
        zero_lt_one zero_lt_one)⟩

/-- For `0 ≤ L`, `N` unit squares admit an oriented square packing in `rectBox L L` if and only if
`minSquarePackingSide N ≤ L`. -/
theorem hasOrientedSquarePackingIn_rectBox_iff_minSquarePackingSide_le {N : ℕ} {L : ℝ}
    (hL : 0 ≤ L) :
    HasOrientedSquarePackingIn (fun _ : Fin N ↦ (1 : ℝ)) (rectBox L L) ↔
      minSquarePackingSide N ≤ L :=
  ⟨minSquarePackingSide_le_of_hasPacking hL, fun hle ↦
    (hasOrientedSquarePackingIn_minSquarePackingSide N).mono_set (rectBox_mono hle hle)⟩

/-- Area lower bound `√N ≤ minSquarePackingSide N` for all `N : ℕ`. -/
theorem sqrt_le_minSquarePackingSide (N : ℕ) :
    Real.sqrt (N : ℝ) ≤ minSquarePackingSide N := by
  have hcard := card_unit_le_mul_of_hasOrientedSquarePackingIn_rectBox
    (minSquarePackingSide_nonneg N) (minSquarePackingSide_nonneg N)
    (hasOrientedSquarePackingIn_minSquarePackingSide N)
  rw [Fintype.card_fin] at hcard
  exact Real.sqrt_le_iff.mpr ⟨minSquarePackingSide_nonneg N, by nlinarith⟩

/-- Grid upper bound `minSquarePackingSide N ≤ ⌈√N⌉₊` for all `N : ℕ`. -/
theorem minSquarePackingSide_le_ceil_sqrt (N : ℕ) :
    minSquarePackingSide N ≤ (Nat.ceil (Real.sqrt (N : ℝ)) : ℝ) := by
  set m : ℕ := Nat.ceil (Real.sqrt (N : ℝ))
  have hN_le_m2 : N ≤ m ^ 2 := by
    have hsq : (N : ℝ) ≤ (m : ℝ) ^ 2 := by
      calc (N : ℝ) = Real.sqrt (N : ℝ) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
        _ ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
    exact_mod_cast hsq
  exact minSquarePackingSide_le_of_hasPacking (Nat.cast_nonneg m)
    ((hasOrientedSquarePackingIn_grid m).comp_injective (Fin.castLE_injective hN_le_m2))

/-- Exact evaluation at perfect squares: `minSquarePackingSide (m ^ 2) = m`. -/
theorem minSquarePackingSide_sq (m : ℕ) :
    minSquarePackingSide (m ^ 2) = (m : ℝ) := by
  refine le_antisymm
    (minSquarePackingSide_le_of_hasPacking (Nat.cast_nonneg m)
      (hasOrientedSquarePackingIn_grid m)) ?_
  have hlow := sqrt_le_minSquarePackingSide (m ^ 2)
  have hsqrt : Real.sqrt ((m ^ 2 : ℕ) : ℝ) = (m : ℝ) := by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg m)
  rwa [hsqrt] at hlow

/-- `minSquarePackingSide 0 = 0`. -/
@[simp]
theorem minSquarePackingSide_zero : minSquarePackingSide 0 = 0 := by
  simpa using minSquarePackingSide_sq 0

/-- `minSquarePackingSide 1 = 1`. -/
@[simp]
theorem minSquarePackingSide_one : minSquarePackingSide 1 = 1 := by
  simpa using minSquarePackingSide_sq 1

/-- The feasible cardinality set defining `maxRectUnitSquarePacking a b` is bounded above. -/
theorem maxRectUnitSquarePacking_bddAbove (a b : ℝ) :
    BddAbove {M : ℕ | ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
      HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b')} := by
  refine ⟨Nat.floor (max (a * b) 0), ?_⟩
  rintro M ⟨a', b', ha'0, ha', hb'0, hb', hpack⟩
  have hcard := card_unit_le_mul_of_hasOrientedSquarePackingIn_rectBox ha'0.le hb'0.le hpack
  rw [Fintype.card_fin] at hcard
  have hab : a' * b' ≤ max (a * b) 0 :=
    (mul_le_mul ha'.le hb'.le hb'0.le (ha'0.trans ha').le).trans (le_max_left _ _)
  exact Nat.le_floor (hcard.trans hab)

/-- Any packing of `M` unit squares in `rectBox a' b'` with `0 < a' < a` and `0 < b' < b` gives
`M ≤ maxRectUnitSquarePacking a b`. -/
theorem le_maxRectUnitSquarePacking {M : ℕ} {a b a' b' : ℝ}
    (ha'0 : 0 < a') (ha' : a' < a) (hb'0 : 0 < b') (hb' : b' < b)
    (h : HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b')) :
    M ≤ maxRectUnitSquarePacking a b :=
  le_csSup (maxRectUnitSquarePacking_bddAbove a b) ⟨a', b', ha'0, ha', hb'0, hb', h⟩

/-- Discrete attainment: for `0 < a` and `0 < b`, `maxRectUnitSquarePacking a b` unit squares admit
an oriented square packing in some subrectangle `rectBox a' b'` with `0 < a' < a`, `0 < b' < b`. -/
theorem exists_hasOrientedSquarePackingIn_maxRectUnitSquarePacking {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
      HasOrientedSquarePackingIn
        (fun _ : Fin (maxRectUnitSquarePacking a b) ↦ (1 : ℝ)) (rectBox a' b') := by
  have hne : {M : ℕ | ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
      HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b')}.Nonempty :=
    ⟨0, a / 2, b / 2, by linarith, by linarith, by linarith, by linarith,
      Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  exact Nat.sSup_mem hne (maxRectUnitSquarePacking_bddAbove a b)

/-- Strict upper-bound characterization of `maxRectUnitSquarePacking a b < M`. -/
theorem maxRectUnitSquarePacking_lt_iff {a b : ℝ} {M : ℕ} :
    maxRectUnitSquarePacking a b < M ↔
      0 < M ∧ ∀ a' b' : ℝ, 0 < a' → a' < a → 0 < b' → b' < b →
        ¬ HasOrientedSquarePackingIn (fun _ : Fin M ↦ (1 : ℝ)) (rectBox a' b') := by
  constructor
  · intro hlt
    exact ⟨Nat.zero_lt_of_lt hlt, fun _ _ ha'0 ha' hb'0 hb' hpack ↦
      not_le_of_gt hlt (le_maxRectUnitSquarePacking ha'0 ha' hb'0 hb' hpack)⟩
  · rintro ⟨hMpos, hno⟩
    by_cases hab : 0 < a ∧ 0 < b
    · obtain ⟨a', b', ha'0, ha', hb'0, hb', hpack⟩ :=
        exists_hasOrientedSquarePackingIn_maxRectUnitSquarePacking hab.1 hab.2
      by_contra hge
      push Not at hge
      exact hno a' b' ha'0 ha' hb'0 hb' (hpack.comp_injective (Fin.castLE_injective hge))
    · have hempty : {K : ℕ | ∃ a' b' : ℝ, 0 < a' ∧ a' < a ∧ 0 < b' ∧ b' < b ∧
          HasOrientedSquarePackingIn (fun _ : Fin K ↦ (1 : ℝ)) (rectBox a' b')} = ∅ := by
        ext K
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨a', b', ha'0, ha', hb'0, hb', _⟩
        exact hab ⟨ha'0.trans ha', hb'0.trans hb'⟩
      rw [maxRectUnitSquarePacking_def, hempty, csSup_empty]
      exact hMpos

private lemma hasOrientedSquarePackingIn_swap_rectBox {ι : Type*} {s : ι → ℝ} {a b : ℝ}
    (h : HasOrientedSquarePackingIn s (rectBox a b)) :
    HasOrientedSquarePackingIn s (rectBox b a) := by
  obtain ⟨c, θ, hsub, hdisj⟩ := h
  have hcoord : ∀ (p q : EuclideanSpace ℝ (Fin 2)) (φ : ℝ),
      planarRot φ (planarPoint (p 1) (p 0) - planarPoint (q 1) (q 0)) =
        planarPoint ((planarRot (-φ) (p - q)) 1) ((planarRot (-φ) (p - q)) 0) := fun p q φ ↦ by
    ext d; fin_cases d <;> (simp [Real.cos_neg, Real.sin_neg]; ring)
  refine ⟨fun i ↦ planarPoint ((c i) 1) ((c i) 0), fun i ↦ -θ i,
    fun i hi p hp ↦ ?_, fun i j hij hi hj ↦ ?_⟩
  · have hswap : planarPoint (p 1) (p 0) ∈ orientedSquare (c i) (s i) (θ i) := by
      rw [mem_orientedSquare_iff, mem_centeredSquare_iff] at hp ⊢
      have hc := hcoord (planarPoint (p 1) (p 0)) (c i) (θ i)
      simp only [planarPoint_apply_zero, planarPoint_apply_one, planarPoint_eta] at hc
      rw [neg_neg, hc] at hp
      simp only [planarPoint_apply_zero, planarPoint_apply_one] at hp
      exact ⟨hp.2, hp.1⟩
    have hmem := mem_rectBox_iff.mp (hsub i hi hswap)
    simp only [planarPoint_apply_zero, planarPoint_apply_one] at hmem
    exact ⟨hmem.2, hmem.1⟩
  · rw [Set.disjoint_left]
    intro p hpi hpj
    have hmem : ∀ m : ι,
        p ∈ orientedSquareOpen (planarPoint ((c m) 1) ((c m) 0)) (s m) (-θ m) →
          planarPoint (p 1) (p 0) ∈ orientedSquareOpen (c m) (s m) (θ m) := fun m hpm ↦ by
      rw [mem_orientedSquareOpen_iff] at hpm ⊢
      have hc := hcoord (planarPoint (p 1) (p 0)) (c m) (θ m)
      simp only [planarPoint_apply_zero, planarPoint_apply_one, planarPoint_eta] at hc
      rw [neg_neg, hc] at hpm
      simp only [planarPoint_apply_zero, planarPoint_apply_one] at hpm
      exact ⟨hpm.2, hpm.1⟩
    exact Set.disjoint_left.mp (hdisj i j hij hi hj) (hmem i hpi) (hmem j hpj)

/-- Symmetry of `maxRectUnitSquarePacking` under exchanging width and height. -/
theorem maxRectUnitSquarePacking_swap (a b : ℝ) :
    maxRectUnitSquarePacking a b = maxRectUnitSquarePacking b a := by
  rw [maxRectUnitSquarePacking_def, maxRectUnitSquarePacking_def]
  congr 1
  ext M
  exact ⟨fun ⟨a', b', ha'0, ha', hb'0, hb', hp⟩ ↦
      ⟨b', a', hb'0, hb', ha'0, ha', hasOrientedSquarePackingIn_swap_rectBox hp⟩,
    fun ⟨b', a', hb'0, hb', ha'0, ha', hp⟩ ↦
      ⟨a', b', ha'0, ha', hb'0, hb', hasOrientedSquarePackingIn_swap_rectBox hp⟩⟩

/-! ### Concrete witnesses and exact values for `N = 2`, `N = 3`, and rotated unit square -/

/-- Two unit squares admit an oriented square packing inside `rectBox 2 2`. -/
theorem hasOrientedSquarePackingIn_two_unit_rectBox_two :
    HasOrientedSquarePackingIn (fun _ : Fin 2 ↦ (1 : ℝ)) (rectBox 2 2) := by
  simpa [Function.comp_def] using (hasOrientedSquarePackingIn_grid 2).comp_injective
    (Fin.castLE_injective (by decide : 2 ≤ 2 ^ 2))

private lemma center_rectBox_mem_orientedSquareOpen_of_subset
    {c : EuclideanSpace ℝ (Fin 2)} {θ L : ℝ} (hL : L < 2)
    (hsub : orientedSquare c 1 θ ⊆ rectBox L L) :
    planarPoint (L / 2) (L / 2) ∈ orientedSquareOpen c 1 θ := by
  set α : ℝ := Real.cos θ
  set β : ℝ := Real.sin θ
  set M : ℝ := (|α| + |β|) / 2
  have hM_def : M = (|α| + |β|) / 2 := rfl
  have hsq1 : α ^ 2 + β ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hM_ge : 1 / 2 ≤ M := by
    have habs_nn : 0 ≤ |α| + |β| := add_nonneg (abs_nonneg α) (abs_nonneg β)
    have habs_sq : 1 ≤ (|α| + |β|) ^ 2 := by
      have : (|α| + |β|) ^ 2 = α ^ 2 + β ^ 2 + 2 * (|α| * |β|) := by
        calc (|α| + |β|) ^ 2 = |α| ^ 2 + |β| ^ 2 + 2 * (|α| * |β|) := by ring
          _ = α ^ 2 + β ^ 2 + 2 * (|α| * |β|) := by rw [sq_abs, sq_abs]
      nlinarith [mul_nonneg (abs_nonneg α) (abs_nonneg β)]
    have habs1 : 1 ≤ |α| + |β| := by nlinarith
    linarith
  have hc_mem : ∀ k : Fin 4, orientedSquareCorner c 1 θ k ∈ rectBox L L :=
    fun k ↦ hsub (orientedSquareCorner_mem_orientedSquare zero_le_one k)
  have h0 := hc_mem 0; have h1 := hc_mem 1; have h2 := hc_mem 2; have h3 := hc_mem 3
  simp only [mem_rectBox_iff, Set.mem_Icc, orientedSquareCorner_def, PiLp.add_apply,
    planarRot_apply_zero, planarRot_apply_one, squareCorner_zero, squareCorner_one,
    squareCorner_two, squareCorner_three, planarPoint_apply_zero, planarPoint_apply_one]
    at h0 h1 h2 h3
  have hc_bounds : M ≤ c 0 ∧ c 0 ≤ L - M ∧ M ≤ c 1 ∧ c 1 ≤ L - M := by
    rcases le_total 0 α with hα | hα <;> rcases le_total 0 β with hβ | hβ
    · have hM_eq : M = (α + β) / 2 := by simp [M, abs_of_nonneg hα, abs_of_nonneg hβ]
      exact ⟨by linarith [h1.1.1], by linarith [h3.1.2],
        by linarith [h0.2.1], by linarith [h2.2.2]⟩
    · have hM_eq : M = (α - β) / 2 := by simp [M, abs_of_nonneg hα, abs_of_nonpos hβ]; ring
      exact ⟨by linarith [h0.1.1], by linarith [h2.1.2],
        by linarith [h3.2.1], by linarith [h1.2.2]⟩
    · have hM_eq : M = (-α + β) / 2 := by simp [M, abs_of_nonpos hα, abs_of_nonneg hβ]
      exact ⟨by linarith [h2.1.1], by linarith [h0.1.2],
        by linarith [h1.2.1], by linarith [h3.2.2]⟩
    · have hM_eq : M = (-α - β) / 2 := by simp [M, abs_of_nonpos hα, abs_of_nonpos hβ]; ring
      exact ⟨by linarith [h3.1.1], by linarith [h1.1.2],
        by linarith [h2.2.1], by linarith [h0.2.2]⟩
  have hdx : |L / 2 - c 0| ≤ L / 2 - M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdy : |L / 2 - c 1| ≤ L / 2 - M := abs_le.mpr ⟨by linarith, by linarith⟩
  have hprod_lt : 2 * M * (L / 2 - M) < 1 / 2 := by
    have hid : 2 * M * (L / 2 - M) = 1 / 2 - 2 * (M - 1 / 2) ^ 2 + M * (L - 2) := by ring
    nlinarith [sq_nonneg (M - 1 / 2), hid]
  rw [mem_orientedSquareOpen_iff, Set.mem_Ioo, Set.mem_Ioo]
  simp only [planarRot_apply_zero, planarRot_apply_one, Real.cos_neg, Real.sin_neg,
    PiLp.sub_apply, planarPoint_apply_zero, planarPoint_apply_one]
  have hq0_abs : |α * (L / 2 - c 0) - (-β) * (L / 2 - c 1)| < 1 / 2 := by
    calc |α * (L / 2 - c 0) - (-β) * (L / 2 - c 1)|
        = |α * (L / 2 - c 0) + β * (L / 2 - c 1)| := by ring_nf
      _ ≤ |α * (L / 2 - c 0)| + |β * (L / 2 - c 1)| := abs_add_le _ _
      _ = |α| * |L / 2 - c 0| + |β| * |L / 2 - c 1| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * (L / 2 - M) + |β| * (L / 2 - M) :=
          add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg α))
            (mul_le_mul_of_nonneg_left hdy (abs_nonneg β))
      _ = 2 * M * (L / 2 - M) := by rw [hM_def]; ring
      _ < 1 / 2 := hprod_lt
  have hq1_abs : |(-β) * (L / 2 - c 0) + α * (L / 2 - c 1)| < 1 / 2 := by
    calc |(-β) * (L / 2 - c 0) + α * (L / 2 - c 1)|
        ≤ |(-β) * (L / 2 - c 0)| + |α * (L / 2 - c 1)| := abs_add_le _ _
      _ = |β| * |L / 2 - c 0| + |α| * |L / 2 - c 1| := by rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |β| * (L / 2 - M) + |α| * (L / 2 - M) :=
          add_le_add (mul_le_mul_of_nonneg_left hdx (abs_nonneg β))
            (mul_le_mul_of_nonneg_left hdy (abs_nonneg α))
      _ = 2 * M * (L / 2 - M) := by rw [hM_def]; ring
      _ < 1 / 2 := hprod_lt
  obtain ⟨hq0_l, hq0_u⟩ := abs_lt.mp hq0_abs
  obtain ⟨hq1_l, hq1_u⟩ := abs_lt.mp hq1_abs
  exact ⟨⟨by linarith, hq0_u⟩, ⟨by linarith, hq1_u⟩⟩

/-- Two arbitrarily-oriented unit squares cannot be packed inside `rectBox L L` when `L < 2`. -/
theorem not_hasOrientedSquarePackingIn_two_unit_rectBox_lt_two {L : ℝ} (hL : L < 2) :
    ¬ HasOrientedSquarePackingIn (fun _ : Fin 2 ↦ (1 : ℝ)) (rectBox L L) := by
  rintro ⟨c, θ, hsub, hdisj⟩
  have hp0 := center_rectBox_mem_orientedSquareOpen_of_subset hL (hsub 0 zero_lt_one)
  have hp1 := center_rectBox_mem_orientedSquareOpen_of_subset hL (hsub 1 zero_lt_one)
  exact Set.disjoint_left.mp (hdisj 0 1 (by decide) zero_lt_one zero_lt_one) hp0 hp1

/-- Exact evaluation `minSquarePackingSide 2 = 2`. -/
@[simp]
theorem minSquarePackingSide_two : minSquarePackingSide 2 = 2 := by
  refine le_antisymm
    (minSquarePackingSide_le_of_hasPacking (by norm_num)
      hasOrientedSquarePackingIn_two_unit_rectBox_two) ?_
  by_contra hlt
  push Not at hlt
  exact not_hasOrientedSquarePackingIn_two_unit_rectBox_lt_two hlt
    (hasOrientedSquarePackingIn_minSquarePackingSide 2)

/-- Exact evaluation `minSquarePackingSide 3 = 2`. -/
@[simp]
theorem minSquarePackingSide_three : minSquarePackingSide 3 = 2 := by
  refine le_antisymm ?_ ?_
  · have hpack3 : HasOrientedSquarePackingIn (fun _ : Fin 3 ↦ (1 : ℝ)) (rectBox 2 2) := by
      simpa [Function.comp_def] using (hasOrientedSquarePackingIn_grid 2).comp_injective
        (Fin.castLE_injective (by decide : 3 ≤ 2 ^ 2))
    exact minSquarePackingSide_le_of_hasPacking (by norm_num) hpack3
  · by_contra hlt
    push Not at hlt
    have hpack2 : HasOrientedSquarePackingIn (fun _ : Fin 2 ↦ (1 : ℝ))
        (rectBox (minSquarePackingSide 3) (minSquarePackingSide 3)) :=
      (hasOrientedSquarePackingIn_minSquarePackingSide 3).comp_injective
        (Fin.castLE_injective (by decide : 2 ≤ 3))
    exact not_hasOrientedSquarePackingIn_two_unit_rectBox_lt_two hlt hpack2

/-- Explicit rotated-square witness: a unit square centered at `(√2/2, √2/2)` and rotated by `π/4`
packs inside `rectBox √2 √2`. -/
private theorem isOrientedSquarePackingIn_unit_rotated_witness :
    IsOrientedSquarePackingIn (fun _ : Fin 1 ↦ (1 : ℝ))
      (rectBox (Real.sqrt 2) (Real.sqrt 2))
      (fun _ ↦ planarPoint (Real.sqrt 2 / 2) (Real.sqrt 2 / 2))
      (fun _ ↦ Real.pi / 4) := by
  refine ⟨fun _ _ ↦ ?_, fun i j hij _ _ ↦ (hij (Subsingleton.elim i j)).elim⟩
  rw [orientedSquare_eq_convexHull_corners zero_le_one]
  refine convexHull_min ?_ (convex_rectBox _ _)
  rintro _ ⟨k, rfl⟩
  have hsqrt : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, orientedSquareCorner_def,
      squareCorner_zero, squareCorner_one, squareCorner_two, squareCorner_three, mem_rectBox_iff,
      Set.mem_Icc, PiLp.add_apply, planarRot_apply_zero, planarRot_apply_one,
      planarPoint_apply_zero, planarPoint_apply_one, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Existence witness corresponding to a unit square rotated by `π/4` in `rectBox √2 √2`. -/
private theorem hasOrientedSquarePackingIn_unit_rotated_witness :
    HasOrientedSquarePackingIn (fun _ : Fin 1 ↦ (1 : ℝ))
      (rectBox (Real.sqrt 2) (Real.sqrt 2)) :=
  ⟨_, _, isOrientedSquarePackingIn_unit_rotated_witness⟩

end OptimalSideAndRectPacking

end PaperLib.EuclideanGeometry
