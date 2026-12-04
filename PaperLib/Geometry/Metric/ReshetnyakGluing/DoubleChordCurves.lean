module

public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Euclidean.AnnulusTrilateration
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Metric.ReshetnyakGluing.MetricGlue
public import TauCeti.Topology.JordanCurve.Basic

/-!
# Geodesic Chords, Jordan Curves, and Half-Surface Partitions on Metric Doubles

This module develops closed geodesic-segment Jordan curves and two-disk topological partitions on
the metric double `PaperLib.Metric.MetricGlue hi hi` obtained by gluing two copies of a planar
compact convex body `K : ConvexBody (EuclideanSpace ℝ (Fin 2))` along an isometric seam
inclusion `i : frontier (K : Set _) → (K : Set _)`:

1. **Clamped affine geodesic segments on sheet inclusions**:
   - `PaperLib.Metric.MetricGlue.bodyChordArcLeft` and
     `PaperLib.Metric.MetricGlue.bodyChordArcRight` lift any affine chord `AffineMap.lineMap x y`
     inside `K` to global minimizing geodesic segments (`TauCeti.IsGeodesicSegment`) on
     `PaperLib.Metric.MetricGlue hi hi`, tracing out the lifted Euclidean segment `segment ℝ x y`
     on the respective sheet.
2. **Double-chord Jordan curve and symmetric half-surface partition**:
   - `PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_doubleChord`: for any two distinct
     boundary points `a, b ∈ frontier (K : Set _)` whose open chord `openSegment ℝ a b` lies in
     `interior (K : Set _)`, the union of `[a, b]` across both sheets is a `TauCeti.IsJordanCurve`
     partitioning `PaperLib.Metric.MetricGlue hi hi` into two closed sets `M⁺` and `M⁻` covering
     `Set.univ` with `M⁺ ∩ M⁻` equal to the double-chord curve.
3. **Inscribed convex polygon Jordan curve and cap-glued half-surface partition**:
   - `PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_inscribedPolygon`: for any
     strictly positively convex `k`-gon `poly` ($k \ge 3$) with vertices in `K`, the lifted
     boundary `liftBodySetLeft hi (poly.boundary ℝ)` is a `TauCeti.IsJordanCurve` of minimizing
     geodesic segments partitioning `PaperLib.Metric.MetricGlue hi hi` into
     `M⁺ = liftBodySetLeft hi (poly.hull ℝ)` and
     `M⁻ = liftBodySetLeft hi (closure (K \ poly.hull ℝ)) ∪ Set.range (inr hi hi)`.

## Main definitions

- `PaperLib.Metric.MetricGlue.liftBodySetLeft`, `PaperLib.Metric.MetricGlue.liftBodySetRight`,
  `PaperLib.Metric.MetricGlue.bodyChordArcLeft`, `PaperLib.Metric.MetricGlue.bodyChordArcRight`:
  left- and right-sheet subset lifts and clamped affine geodesic chord arcs.

## Main results

- `PaperLib.Metric.MetricGlue.isGeodesicSegment_bodyChordArcLeft`,
  `PaperLib.Metric.MetricGlue.isGeodesicSegment_bodyChordArcRight`: sheet-lifted affine chords are
  global minimizing geodesic segments.
- `PaperLib.Metric.MetricGlue.image_bodyChordArcLeft_Icc`,
  `PaperLib.Metric.MetricGlue.image_bodyChordArcRight_Icc`: `[0, 1]`-images of clamped affine
  chords equal sheet lifts of Euclidean segments.
- `PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_doubleChord`: double-chord Jordan
  curve and symmetric closed half-surface partition.
- `PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_inscribedPolygon`: inscribed convex
  polygon Jordan curve and cap-glued closed half-surface partition.

## References

- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, Berlin,
  1999, `doi:10.1007/978-3-662-12494-9`.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, Providence, RI, 2001, `doi:10.1090/gsm/033`.
-/

public section

open Set _root_.Metric Topology EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace PaperLib.Metric.MetricGlue

section ChordGeodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : ConvexBody E} {i : frontier (K : Set E) → (K : Set E)}

/-- Left-sheet image in `PaperLib.Metric.MetricGlue hi hi` of `{x ∈ K | x ∈ S}`. -/
def liftBodySetLeft (hi : Isometry i) (S : Set E) : Set (MetricGlue hi hi) :=
  inl hi hi '' {x : (K : Set E) | x.1 ∈ S}

/-- Right-sheet image in `PaperLib.Metric.MetricGlue hi hi` of `{x ∈ K | x ∈ S}`. -/
def liftBodySetRight (hi : Isometry i) (S : Set E) : Set (MetricGlue hi hi) :=
  inr hi hi '' {x : (K : Set E) | x.1 ∈ S}

theorem liftBodySetLeft_def (hi : Isometry i) (S : Set E) :
    liftBodySetLeft hi S = inl hi hi '' {x : (K : Set E) | x.1 ∈ S} := by
  rfl

theorem liftBodySetRight_def (hi : Isometry i) (S : Set E) :
    liftBodySetRight hi S = inr hi hi '' {x : (K : Set E) | x.1 ∈ S} := by
  rfl

theorem mem_liftBodySetLeft_iff (hi : Isometry i) {S : Set E} {p : MetricGlue hi hi} :
    p ∈ liftBodySetLeft hi S ↔ ∃ x : (K : Set E), x.1 ∈ S ∧ inl hi hi x = p :=
  Iff.rfl

theorem mem_liftBodySetRight_iff (hi : Isometry i) {S : Set E} {p : MetricGlue hi hi} :
    p ∈ liftBodySetRight hi S ↔ ∃ x : (K : Set E), x.1 ∈ S ∧ inr hi hi x = p :=
  Iff.rfl

/-- Clamped affine chord `t ↦ inl (lineMap x y (projIcc 0 1 t))` on the left sheet of
`PaperLib.Metric.MetricGlue hi hi`. -/
noncomputable def bodyChordArcLeft (hi : Isometry i) (x y : (K : Set E)) (t : ℝ) :
    MetricGlue hi hi :=
  inl hi hi ⟨AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ),
    K.convex.lineMap_mem x.2 y.2 (projIcc 0 1 zero_le_one t).2⟩

/-- Clamped affine chord `t ↦ inr (lineMap x y (projIcc 0 1 t))` on the right sheet of
`PaperLib.Metric.MetricGlue hi hi`. -/
noncomputable def bodyChordArcRight (hi : Isometry i) (x y : (K : Set E)) (t : ℝ) :
    MetricGlue hi hi :=
  inr hi hi ⟨AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ),
    K.convex.lineMap_mem x.2 y.2 (projIcc 0 1 zero_le_one t).2⟩

@[simp]
theorem bodyChordArcLeft_zero (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcLeft hi x y 0 = inl hi hi x := by
  simp [bodyChordArcLeft]

@[simp]
theorem bodyChordArcLeft_one (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcLeft hi x y 1 = inl hi hi y := by
  simp [bodyChordArcLeft]

@[simp]
theorem bodyChordArcRight_zero (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcRight hi x y 0 = inr hi hi x := by
  simp [bodyChordArcRight]

@[simp]
theorem bodyChordArcRight_one (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcRight hi x y 1 = inr hi hi y := by
  simp [bodyChordArcRight]

theorem isGeodesicSegment_bodyChordArcLeft [Nonempty (frontier (K : Set E))]
    (hi : Isometry i) (x y : (K : Set E)) :
    TauCeti.IsGeodesicSegment (bodyChordArcLeft hi x y) (inl hi hi x) (inl hi hi y) where
  source := bodyChordArcLeft_zero hi x y
  target := bodyChordArcLeft_one hi x y
  dist_eq s hs t ht := by
    have hs_eq : (projIcc 0 1 zero_le_one s : ℝ) = s := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rw [bodyChordArcLeft, bodyChordArcLeft, dist_inl_inl, dist_inl_inl,
      Subtype.dist_eq, Subtype.dist_eq]
    change dist (AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one s : ℝ))
        (AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ)) =
      |s - t| * dist x.1 y.1
    rw [hs_eq, ht_eq, ← Real.dist_eq, dist_lineMap_lineMap]

theorem isGeodesicSegment_bodyChordArcRight [Nonempty (frontier (K : Set E))]
    (hi : Isometry i) (x y : (K : Set E)) :
    TauCeti.IsGeodesicSegment (bodyChordArcRight hi x y) (inr hi hi x) (inr hi hi y) where
  source := bodyChordArcRight_zero hi x y
  target := bodyChordArcRight_one hi x y
  dist_eq s hs t ht := by
    have hs_eq : (projIcc 0 1 zero_le_one s : ℝ) = s := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one hs)
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rw [bodyChordArcRight, bodyChordArcRight, dist_inr_inr, dist_inr_inr,
      Subtype.dist_eq, Subtype.dist_eq]
    change dist (AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one s : ℝ))
        (AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ)) =
      |s - t| * dist x.1 y.1
    rw [hs_eq, ht_eq, ← Real.dist_eq, dist_lineMap_lineMap]

theorem image_bodyChordArcLeft_Icc (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcLeft hi x y '' Icc 0 1 = liftBodySetLeft hi (segment ℝ x.1 y.1) := by
  ext p
  simp only [mem_image, mem_liftBodySetLeft_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    refine ⟨⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩, ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    · dsimp only [bodyChordArcLeft]
      congr 1
      apply Subtype.ext
      change AffineMap.lineMap x.1 y.1 t = AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ)
      rw [ht_eq]
  · rintro ⟨z, hz_seg, rfl⟩
    rw [segment_eq_image_lineMap] at hz_seg
    rcases hz_seg with ⟨t, ht, hline⟩
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    refine ⟨t, ht, ?_⟩
    dsimp only [bodyChordArcLeft]
    congr 1
    apply Subtype.ext
    change AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ) = z.1
    rw [ht_eq, hline]

theorem image_bodyChordArcRight_Icc (hi : Isometry i) (x y : (K : Set E)) :
    bodyChordArcRight hi x y '' Icc 0 1 = liftBodySetRight hi (segment ℝ x.1 y.1) := by
  ext p
  simp only [mem_image, mem_liftBodySetRight_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    refine ⟨⟨AffineMap.lineMap x.1 y.1 t, K.convex.lineMap_mem x.2 y.2 ht⟩, ?_, ?_⟩
    · rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    · dsimp only [bodyChordArcRight]
      congr 1
      apply Subtype.ext
      change AffineMap.lineMap x.1 y.1 t = AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ)
      rw [ht_eq]
  · rintro ⟨z, hz_seg, rfl⟩
    rw [segment_eq_image_lineMap] at hz_seg
    rcases hz_seg with ⟨t, ht, hline⟩
    have ht_eq : (projIcc 0 1 zero_le_one t : ℝ) = t := by
      simpa using congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    refine ⟨t, ht, ?_⟩
    dsimp only [bodyChordArcRight]
    congr 1
    apply Subtype.ext
    change AffineMap.lineMap x.1 y.1 (projIcc 0 1 zero_le_one t : ℝ) = z.1
    rw [ht_eq, hline]

end ChordGeodesics

/-! ### 2. Double-Chord Jordan Curve and Symmetric Half-Surface Partition -/

section DoubleChordPartition

private lemma isClosed_liftBodySetLeft
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {i : frontier (K : Set (EuclideanSpace ℝ (Fin 2))) → (K : Set (EuclideanSpace ℝ (Fin 2)))}
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (hi : Isometry i) (hF : IsClosed (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsClosed S) :
    IsClosed (liftBodySetLeft hi S) := by
  have : CompleteSpace (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) := hF.completeSpace_coe
  have hsub_closed : IsClosed {x : (K : Set (EuclideanSpace ℝ (Fin 2))) | x.1 ∈ S} :=
    hS.preimage continuous_subtype_val
  have hK_cpt : CompactSpace (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_iff_compactSpace.mp K.isCompact
  exact (hsub_closed.isCompact.image (isometry_inl hi hi).continuous).isClosed

private lemma isClosed_liftBodySetRight
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {i : frontier (K : Set (EuclideanSpace ℝ (Fin 2))) → (K : Set (EuclideanSpace ℝ (Fin 2)))}
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (hi : Isometry i) (hF : IsClosed (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsClosed S) :
    IsClosed (liftBodySetRight hi S) := by
  have : CompleteSpace (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) := hF.completeSpace_coe
  have hsub_closed : IsClosed {x : (K : Set (EuclideanSpace ℝ (Fin 2))) | x.1 ∈ S} :=
    hS.preimage continuous_subtype_val
  have hK_cpt : CompactSpace (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    isCompact_iff_compactSpace.mp K.isCompact
  exact (hsub_closed.isCompact.image (isometry_inr hi hi).continuous).isClosed

private lemma combo_mem_interior_of_mem_interior
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {x m : EuclideanSpace ℝ (Fin 2)} {lam : ℝ}
    (hxK : x ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hm_int : m ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hlam0 : 0 ≤ lam) (h1m : 0 < 1 - lam) :
    lam • x + (1 - lam) • m ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hm_int)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - lam) * r, mul_pos h1m hr_pos, fun y hy ↦ ?_⟩
  let m' : EuclideanSpace ℝ (Fin 2) := (1 - lam)⁻¹ • (y - lam • x)
  have hm'_ball : m' ∈ Metric.ball m r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : m' - m = (1 - lam)⁻¹ • (y - (lam • x + (1 - lam) • m)) := by
      dsimp [m']
      rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ h1m.ne']
      abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1m.le), ← dist_eq_norm]
    exact (inv_mul_lt_iff₀ h1m).mpr (Metric.mem_ball.mp hy)
  have hy_eq : y = lam • x + (1 - lam) • m' := by
    dsimp [m']
    rw [smul_inv_smul₀ h1m.ne', add_sub_cancel]
  rw [hy_eq]
  exact K.convex hxK (interior_subset (hball hm'_ball)) hlam0 h1m.le (by ring)

private lemma mem_segment_of_mem_body_and_perp_eq_zero
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {a b x : EuclideanSpace ℝ (Fin 2)}
    (ha_fr : a ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hb_fr : b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hab : a ≠ b)
    (hopen : openSegment ℝ a b ⊆ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hxK : x ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hperp : ⟪x - a, rot90 (b - a)⟫ = 0) :
    x ∈ segment ℝ a b := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hba_sq_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba_ne)
  have hsq_coord : (b - a) 0 ^ 2 + (b - a) 1 ^ 2 = ‖b - a‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sq_sqrt (by positivity)]
    simp [Real.norm_eq_abs, sq_abs]
  have hsum_pos : 0 < (b - a) 0 ^ 2 + (b - a) 1 ^ 2 := hsq_coord.symm ▸ hba_sq_pos
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = ⟪x - a, b - a⟫ / ‖b - a‖ ^ 2 := ⟨_, rfl⟩
  have hx_eq : x = (1 - t) • a + t • b := by
    have hdiff : x - a = t • (b - a) := by
      have hp0 : (x - a) 0 * (-(b - a) 1) + (x - a) 1 * (b - a) 0 = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two] at hperp
        simpa [rot90_apply_zero, rot90_apply_one, mul_comm] using hperp
      have hip : (x - a) 0 * (b - a) 0 + (x - a) 1 * (b - a) 1 =
          t * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) := by
        rw [hsq_coord, ht_def, div_mul_cancel₀ _ hba_sq_pos.ne',
          PiLp.inner_apply, Fin.sum_univ_two]
        simp [mul_comm]
      ext j
      fin_cases j
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have hmul : ((x - a) 0 - t * (b - a) 0) * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) = 0 := by
          linear_combination (b - a) 0 * hip - (b - a) 1 * hp0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_pos.ne')
      · simp only [PiLp.smul_apply, smul_eq_mul]
        have hmul : ((x - a) 1 - t * (b - a) 1) * ((b - a) 0 ^ 2 + (b - a) 1 ^ 2) = 0 := by
          linear_combination (b - a) 1 * hip + (b - a) 0 * hp0
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_pos.ne')
    calc x = a + (x - a) := (add_sub_cancel a x).symm
      _ = a + t • (b - a) := by rw [hdiff]
      _ = (1 - t) • a + t • b := by module
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  have hm_int : m ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) :=
    hopen ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have ht0 : 0 ≤ t := by
    by_contra ht_neg
    push Not at ht_neg
    let lam : ℝ := 1 / (1 - 2 * t)
    have hden_pos : 0 < 1 - 2 * t := by linarith
    have hlam_pos : 0 < lam := div_pos one_pos hden_pos
    have h1m_pos : 0 < 1 - lam := by
      have hsub : 1 - lam = (-2 * t) / (1 - 2 * t) := by
        dsimp [lam]; field_simp [hden_pos.ne']; ring
      rw [hsub]
      exact div_pos (by linarith) hden_pos
    have hcomb_a : lam • x + (1 - lam) • m = a := by
      rw [hx_eq]
      dsimp [m, lam]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden_pos.ne']
      ring
    have ha_int : a ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hcomb_a]
      exact combo_mem_interior_of_mem_interior hxK hm_int hlam_pos.le h1m_pos
    exact ha_fr.2 ha_int
  have ht1 : t ≤ 1 := by
    by_contra ht_gt
    push Not at ht_gt
    let mu : ℝ := 1 / (2 * t - 1)
    have hden_pos : 0 < 2 * t - 1 := by linarith
    have hmu_pos : 0 < mu := div_pos one_pos hden_pos
    have h1m_pos : 0 < 1 - mu := by
      have hsub : 1 - mu = (2 * (t - 1)) / (2 * t - 1) := by
        dsimp [mu]; field_simp [hden_pos.ne']; ring
      rw [hsub]
      exact div_pos (by linarith) hden_pos
    have hcomb_b : mu • x + (1 - mu) • m = b := by
      rw [hx_eq]
      dsimp [m, mu]
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden_pos.ne']
      ring
    have hb_int : b ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hcomb_b]
      exact combo_mem_interior_of_mem_interior hxK hm_int hmu_pos.le h1m_pos
    exact hb_fr.2 hb_int
  exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, hx_eq.symm⟩

/-- **Double-chord Jordan curve and closed half-surface partition**: let
`K : ConvexBody (EuclideanSpace ℝ (Fin 2))` and `a, b ∈ frontier (K : Set _)` with `a ≠ b` and
`openSegment ℝ a b ⊆ interior (K : Set _)`. Then on `PaperLib.Metric.MetricGlue hi hi`, the double
chord `C = liftBodySetLeft hi (segment ℝ a b) ∪ liftBodySetRight hi (segment ℝ a b)` is a
`TauCeti.IsJordanCurve`, and the lifted half-bodies `M⁺` and `M⁻` cut out by
`0 ≤ ⟪x - a, rot90 (b - a)⟫` and `⟪x - a, rot90 (b - a)⟫ ≤ 0` are closed, cover `Set.univ`,
and intersect strictly along `C`. -/
theorem isJordanCurve_and_halfPartition_doubleChord
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {i : frontier (K : Set (EuclideanSpace ℝ (Fin 2))) → (K : Set (EuclideanSpace ℝ (Fin 2)))}
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (hi : Isometry i)
    (hi_val : ∀ z : frontier (K : Set (EuclideanSpace ℝ (Fin 2))),
      (i z : EuclideanSpace ℝ (Fin 2)) = z.1)
    {a b : EuclideanSpace ℝ (Fin 2)}
    (ha_fr : a ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hb_fr : b ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hab : a ≠ b)
    (hopen : openSegment ℝ a b ⊆ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    let Hpos := {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - a, rot90 (b - a)⟫}
    let Hneg := {x : EuclideanSpace ℝ (Fin 2) | ⟪x - a, rot90 (b - a)⟫ ≤ 0}
    let C := liftBodySetLeft hi (segment ℝ a b) ∪ liftBodySetRight hi (segment ℝ a b)
    let Mpos := liftBodySetLeft hi Hpos ∪ liftBodySetRight hi Hpos
    let Mneg := liftBodySetLeft hi Hneg ∪ liftBodySetRight hi Hneg
    TauCeti.IsJordanCurve C ∧
      IsClosed Mpos ∧ IsClosed Mneg ∧
      Mpos ∪ Mneg = Set.univ ∧
      Mpos ∩ Mneg = C := by
  have : CompleteSpace (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  intro Hpos Hneg C Mpos Mneg
  have haK : a ∈ (K : Set _) := K.isClosed.frontier_subset ha_fr
  have hbK : b ∈ (K : Set _) := K.isClosed.frontier_subset hb_fr
  have hinl_eq_inr_a : inl hi hi ⟨a, haK⟩ = inr hi hi ⟨a, haK⟩ := by
    have hia : i ⟨a, ha_fr⟩ = ⟨a, haK⟩ := Subtype.ext (hi_val ⟨a, ha_fr⟩)
    simpa only [hia] using inl_map_eq_inr_map hi hi ⟨a, ha_fr⟩
  have hinl_eq_inr_b : inl hi hi ⟨b, hbK⟩ = inr hi hi ⟨b, hbK⟩ := by
    have hib : i ⟨b, hb_fr⟩ = ⟨b, hbK⟩ := Subtype.ext (hi_val ⟨b, hb_fr⟩)
    simpa only [hib] using inl_map_eq_inr_map hi hi ⟨b, hb_fr⟩
  -- 1. `TauCeti.IsJordanCurve C` via gluing upper & lower semicircles of `Circle`
  have hJordan : TauCeti.IsJordanCurve C := by
    let segPt : Circle → (K : Set (EuclideanSpace ℝ (Fin 2))) := fun z ↦
      have hre : ((1 + (z : ℂ).re) / 2) ∈ Icc (0 : ℝ) 1 := by
        have hsq := Circle.re_sq_add_im_sq z
        have habs : |(z : ℂ).re| ≤ 1 := by
          have : (z : ℂ).re ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (z : ℂ).im]
          exact abs_le_of_sq_le_sq' this zero_le_one |>.2 |> fun h2 ↦
            abs_le.mpr ⟨(abs_le_of_sq_le_sq' this zero_le_one).1, h2⟩
        rcases abs_le.mp habs with ⟨hlo, hhi⟩
        exact ⟨by linarith, by linarith⟩
      ⟨AffineMap.lineMap a b ((1 + (z : ℂ).re) / 2), K.convex.lineMap_mem haK hbK hre⟩
    have hcont_segPt : Continuous segPt := by
      refine Continuous.subtype_mk ?_ _
      simp only [AffineMap.lineMap_apply_module]
      have hre_cont : Continuous (fun z : Circle ↦ (z : ℂ).re) :=
        Complex.continuous_re.comp continuous_subtype_val
      fun_prop
    let φ : Circle → MetricGlue hi hi := fun z ↦
      if (z : ℂ).im ≤ 0 then inr hi hi (segPt z) else inl hi hi (segPt z)
    have hφ_cont : Continuous φ := by
      refine Continuous.if_le ((isometry_inr hi hi).continuous.comp hcont_segPt)
        ((isometry_inl hi hi).continuous.comp hcont_segPt)
        (Complex.continuous_im.comp continuous_subtype_val) continuous_const fun z hz ↦ ?_
      have hre_sq : (z : ℂ).re ^ 2 = 1 := by
        have h := Circle.re_sq_add_im_sq z
        rw [hz] at h
        linarith
      rcases sq_eq_one_iff.mp hre_sq with h1 | hm1
      · have hseg_b : segPt z = ⟨b, hbK⟩ := by
          apply Subtype.ext; simp [segPt, h1]
        rw [hseg_b, hinl_eq_inr_b]
      · have hseg_a : segPt z = ⟨a, haK⟩ := by
          apply Subtype.ext; simp [segPt, hm1]
        rw [hseg_a, hinl_eq_inr_a]
    have hsegPt_inj_re : ∀ z₁ z₂ : Circle, segPt z₁ = segPt z₂ → (z₁ : ℂ).re = (z₂ : ℂ).re := by
      intro z₁ z₂ heq
      have hval : AffineMap.lineMap a b ((1 + (z₁ : ℂ).re) / 2) =
          AffineMap.lineMap a b ((1 + (z₂ : ℂ).re) / 2) := congrArg Subtype.val heq
      have ht := (AffineMap.lineMap_injective ℝ hab) hval
      linarith
    have hopen_of_im_ne_zero : ∀ z : Circle, (z : ℂ).im ≠ 0 →
        (segPt z).1 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro z him
      apply hopen
      have hsq := Circle.re_sq_add_im_sq z
      have him_sq : 0 < (z : ℂ).im ^ 2 := sq_pos_of_ne_zero him
      have hre_sq : (z : ℂ).re ^ 2 < 1 ^ 2 := by linarith
      obtain ⟨hlo, hhi⟩ := abs_lt_of_sq_lt_sq' hre_sq zero_le_one
      let t := (1 + (z : ℂ).re) / 2
      exact ⟨1 - t, t, by dsimp [t]; linarith, by dsimp [t]; linarith, by ring,
        (AffineMap.lineMap_apply_module a b t).symm⟩
    have hφ_inj : Function.Injective φ := by
      intro z₁ z₂ heq
      have circle_eq_of_re_and_im_sign :
          ∀ u v : Circle, (u : ℂ).re = (v : ℂ).re →
            ((0 ≤ (u : ℂ).im ∧ 0 ≤ (v : ℂ).im) ∨ ((u : ℂ).im ≤ 0 ∧ (v : ℂ).im ≤ 0)) →
            u = v := by
        intro u v hre hsign
        have hu := Circle.re_sq_add_im_sq u
        have hv := Circle.re_sq_add_im_sq v
        have him_sq : (u : ℂ).im ^ 2 = (v : ℂ).im ^ 2 := by rw [hre] at hu; linarith
        have habs_im : |(u : ℂ).im| = |(v : ℂ).im| := by
          simpa [Real.sqrt_sq_eq_abs] using congrArg Real.sqrt him_sq
        have him_eq : (u : ℂ).im = (v : ℂ).im := by
          rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [abs_of_nonneg h1, abs_of_nonneg h2] at habs_im
          · have := habs_im
            rw [abs_of_nonpos h1, abs_of_nonpos h2] at this
            linarith
        exact Circle.ext (Complex.ext hre him_eq)
      dsimp [φ] at heq
      split_ifs at heq with h1 h2 h2
      · have hseg_eq := (isometry_inr hi hi).injective heq
        exact circle_eq_of_re_and_im_sign z₁ z₂ (hsegPt_inj_re z₁ z₂ hseg_eq) (Or.inr ⟨h1, h2⟩)
      · push Not at h2
        obtain ⟨z_fr, hz1, hz2⟩ := (inl_eq_inr_iff hi hi (segPt z₂) (segPt z₁)).mp heq.symm
        have hmem_fr : (segPt z₂).1 ∈ frontier (K : Set _) := by
          have hv : (segPt z₂).1 = z_fr.1 := by rw [← hz1, hi_val]
          exact hv ▸ z_fr.2
        exact absurd (hopen_of_im_ne_zero z₂ h2.ne') hmem_fr.2
      · push Not at h1
        obtain ⟨z_fr, hz1, _⟩ := (inl_eq_inr_iff hi hi (segPt z₁) (segPt z₂)).mp heq
        have hmem_fr : (segPt z₁).1 ∈ frontier (K : Set _) := by
          have hv : (segPt z₁).1 = z_fr.1 := by rw [← hz1, hi_val]
          exact hv ▸ z_fr.2
        exact absurd (hopen_of_im_ne_zero z₁ h1.ne') hmem_fr.2
      · push Not at h1 h2
        have hseg_eq := (isometry_inl hi hi).injective heq
        exact circle_eq_of_re_and_im_sign z₁ z₂ (hsegPt_inj_re z₁ z₂ hseg_eq)
          (Or.inl ⟨h1.le, h2.le⟩)
    have hrange_eq : φ '' (Set.univ : Set Circle) = C := by
      ext p
      simp only [mem_image, mem_univ, true_and, C, mem_union,
        mem_liftBodySetLeft_iff, mem_liftBodySetRight_iff]
      constructor
      · rintro ⟨z, rfl⟩
        have hseg_mem : (segPt z).1 ∈ segment ℝ a b := by
          rw [segment_eq_image_lineMap]
          have hsq := Circle.re_sq_add_im_sq z
          have hre_sq : (z : ℂ).re ^ 2 ≤ 1 ^ 2 := by linarith [sq_nonneg (z : ℂ).im]
          obtain ⟨hlo, hhi⟩ := abs_le_of_sq_le_sq' hre_sq zero_le_one
          exact ⟨(1 + (z : ℂ).re) / 2, ⟨by linarith, by linarith⟩, rfl⟩
        dsimp [φ]
        split_ifs
        · exact Or.inr ⟨segPt z, hseg_mem, rfl⟩
        · exact Or.inl ⟨segPt z, hseg_mem, rfl⟩
      · rintro (⟨x, hx_seg, rfl⟩ | ⟨x, hx_seg, rfl⟩)
        · rw [segment_eq_image_lineMap] at hx_seg
          rcases hx_seg with ⟨t, ht, hxt⟩
          by_cases ht01 : t = 0 ∨ t = 1
          · rcases ht01 with rfl | rfl
            · refine ⟨-1, ?_⟩
              have him0 : ((-1 : Circle) : ℂ).im ≤ 0 := by simp
              have hseg_a : segPt (-1) = x := by
                apply Subtype.ext; simp [segPt, ← hxt]
              simp only [φ, him0, ↓reduceIte, hseg_a]
              have hx_a : x = ⟨a, haK⟩ := Subtype.ext (by simpa using hxt.symm)
              rw [hx_a, hinl_eq_inr_a]
            · refine ⟨1, ?_⟩
              have him0 : ((1 : Circle) : ℂ).im ≤ 0 := by simp
              have hseg_b : segPt 1 = x := by
                apply Subtype.ext; simp [segPt, ← hxt]
              simp only [φ, him0, ↓reduceIte, hseg_b]
              have hx_b : x = ⟨b, hbK⟩ := Subtype.ext (by simpa using hxt.symm)
              rw [hx_b, hinl_eq_inr_b]
          · push Not at ht01
            have ht_strict : 0 < t ∧ t < 1 :=
              ⟨lt_of_le_of_ne ht.1 ht01.1.symm, lt_of_le_of_ne ht.2 ht01.2⟩
            let r : Icc (-1 : ℝ) 1 := ⟨2 * t - 1, ⟨by linarith, by linarith⟩⟩
            let z := Circle.upperSemicircle r
            have him_pos : 0 < (z : ℂ).im := by
              rw [Circle.im_upperSemicircle]
              exact Real.sqrt_pos.mpr (by dsimp [r]; nlinarith [ht_strict.1, ht_strict.2])
            have hnot_le : ¬ ((z : ℂ).im ≤ 0) := not_le.mpr him_pos
            have hseg_x : segPt z = x := by
              apply Subtype.ext
              rw [← hxt]
              dsimp [segPt]
              rw [Circle.re_upperSemicircle]
              congr 1
              dsimp [r]; ring
            exact ⟨z, by simp [φ, hnot_le, hseg_x]⟩
        · rw [segment_eq_image_lineMap] at hx_seg
          rcases hx_seg with ⟨t, ht, hxt⟩
          let r : Icc (-1 : ℝ) 1 := ⟨2 * t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
          let z := (Circle.upperSemicircle r)⁻¹
          have him_le : (z : ℂ).im ≤ 0 := by
            simp only [z, Circle.coe_inv_eq_conj, Complex.conj_im, Circle.im_upperSemicircle,
              neg_nonpos]
            exact Real.sqrt_nonneg _
          have hz_re : (z : ℂ).re = 2 * t - 1 := by
            simp [z, r]
          have hseg_x : segPt z = x := by
            apply Subtype.ext
            rw [← hxt]
            dsimp [segPt]
            rw [hz_re]
            congr 1
            ring
          exact ⟨z, by simp [φ, him_le, hseg_x]⟩
    have huniv_jordan : TauCeti.IsJordanCurve (Set.univ : Set Circle) :=
      TauCeti.isJordanCurve_iff.mpr ⟨Homeomorph.Set.univ Circle⟩
    rw [← hrange_eq]
    exact huniv_jordan.image hφ_cont.continuousOn hφ_inj.injOn
  -- 2. Closedness of `Mpos` and `Mneg`
  have hHpos_closed : IsClosed Hpos :=
    isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)
  have hHneg_closed : IsClosed Hneg :=
    isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
  have hMpos_closed : IsClosed Mpos :=
    (isClosed_liftBodySetLeft hi isClosed_frontier hHpos_closed).union
      (isClosed_liftBodySetRight hi isClosed_frontier hHpos_closed)
  have hMneg_closed : IsClosed Mneg :=
    (isClosed_liftBodySetLeft hi isClosed_frontier hHneg_closed).union
      (isClosed_liftBodySetRight hi isClosed_frontier hHneg_closed)
  -- 3. `Mpos ∪ Mneg = Set.univ`
  have hunion : Mpos ∪ Mneg = Set.univ := by
    ext p
    simp only [mem_univ, iff_true, Mpos, Mneg, mem_union]
    induction p using ind with
    | hl x =>
      rcases le_total 0 ⟪x.1 - a, rot90 (b - a)⟫ with hpos | hneg
      · exact Or.inl (Or.inl ⟨x, hpos, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hneg, rfl⟩)
    | hr y =>
      rcases le_total 0 ⟪y.1 - a, rot90 (b - a)⟫ with hpos | hneg
      · exact Or.inl (Or.inr ⟨y, hpos, rfl⟩)
      · exact Or.inr (Or.inr ⟨y, hneg, rfl⟩)
  -- 4. `Mpos ∩ Mneg = C`
  have hinter : Mpos ∩ Mneg = C := by
    have hseg_sub_pos : segment ℝ a b ⊆ Hpos := by
      rintro z ⟨u, v, _, _, huv, rfl⟩
      change 0 ≤ ⟪(u • a + v • b) - a, rot90 (b - a)⟫
      have hdiff : (u • a + v • b) - a = v • (b - a) := by
        calc (u • a + v • b) - a = (u • a + v • b) - (u + v) • a := by rw [huv, one_smul]
          _ = v • (b - a) := by module
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_self_rot90, mul_zero]
    have hseg_sub_neg : segment ℝ a b ⊆ Hneg := by
      rintro z ⟨u, v, _, _, huv, rfl⟩
      change ⟪(u • a + v • b) - a, rot90 (b - a)⟫ ≤ 0
      have hdiff : (u • a + v • b) - a = v • (b - a) := by
        calc (u • a + v • b) - a = (u • a + v • b) - (u + v) • a := by rw [huv, one_smul]
          _ = v • (b - a) := by module
      rw [hdiff, inner_smul_left, RCLike.conj_to_real, inner_self_rot90, mul_zero]
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp_pos, hp_neg⟩
      rcases hp_pos with ⟨x, hx_pos, rfl⟩ | ⟨x, hx_pos, rfl⟩ <;>
        rcases hp_neg with ⟨y, hy_neg, heq⟩ | ⟨y, hy_neg, heq⟩
      · have hxy : x = y := (isometry_inl hi hi).injective heq.symm
        subst hxy
        have h0 : ⟪x.1 - a, rot90 (b - a)⟫ = 0 := le_antisymm hy_neg hx_pos
        exact Or.inl ⟨x, mem_segment_of_mem_body_and_perp_eq_zero ha_fr hb_fr hab hopen x.2 h0, rfl⟩
      · obtain ⟨z, hz1, hz2⟩ := (inl_eq_inr_iff hi hi x y).mp heq.symm
        have hx_z : x.1 = z.1 := by rw [← hz1, hi_val]
        have hy_z : y.1 = z.1 := by rw [← hz2, hi_val]
        have hxy : x.1 = y.1 := hx_z.trans hy_z.symm
        have hy_neg' : ⟪y.1 - a, rot90 (b - a)⟫ ≤ 0 := hy_neg
        rw [← hxy] at hy_neg'
        have h0 : ⟪x.1 - a, rot90 (b - a)⟫ = 0 := le_antisymm hy_neg' hx_pos
        exact Or.inl ⟨x, mem_segment_of_mem_body_and_perp_eq_zero ha_fr hb_fr hab hopen x.2 h0, rfl⟩
      · obtain ⟨z, hz1, hz2⟩ := (inl_eq_inr_iff hi hi y x).mp heq
        have hy_z : y.1 = z.1 := by rw [← hz1, hi_val]
        have hx_z : x.1 = z.1 := by rw [← hz2, hi_val]
        have hxy : y.1 = x.1 := hy_z.trans hx_z.symm
        have hy_neg' : ⟪y.1 - a, rot90 (b - a)⟫ ≤ 0 := hy_neg
        rw [hxy] at hy_neg'
        have h0 : ⟪x.1 - a, rot90 (b - a)⟫ = 0 := le_antisymm hy_neg' hx_pos
        exact Or.inr ⟨x, mem_segment_of_mem_body_and_perp_eq_zero ha_fr hb_fr hab hopen x.2 h0, rfl⟩
      · have hxy : x = y := (isometry_inr hi hi).injective heq.symm
        subst hxy
        have h0 : ⟪x.1 - a, rot90 (b - a)⟫ = 0 := le_antisymm hy_neg hx_pos
        exact Or.inr ⟨x, mem_segment_of_mem_body_and_perp_eq_zero ha_fr hb_fr hab hopen x.2 h0, rfl⟩
    · rintro p (⟨x, hx_seg, rfl⟩ | ⟨x, hx_seg, rfl⟩)
      · exact ⟨Or.inl ⟨x, hseg_sub_pos hx_seg, rfl⟩, Or.inl ⟨x, hseg_sub_neg hx_seg, rfl⟩⟩
      · exact ⟨Or.inr ⟨x, hseg_sub_pos hx_seg, rfl⟩, Or.inr ⟨x, hseg_sub_neg hx_seg, rfl⟩⟩
  exact ⟨hJordan, hMpos_closed, hMneg_closed, hunion, hinter⟩

end DoubleChordPartition

/-! ### 3. Inscribed Convex Polygon Jordan Curve and Half-Surface Partition -/

section InscribedPolygonPartition

/-- **Inscribed convex polygon Jordan curve and cap-glued half-surface partition**: let
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) k` be a strictly positively convex $k$-gon ($k \ge 3$)
whose vertices belong to `K : ConvexBody (EuclideanSpace ℝ (Fin 2))`. Then on
`PaperLib.Metric.MetricGlue hi hi`:
1. `poly.hull ℝ ⊆ (K : Set _)`;
2. `liftBodySetLeft hi (poly.boundary ℝ)` is a `TauCeti.IsJordanCurve` traced by the $k$ minimizing
   geodesic segments `bodyChordArcLeft hi ⟨poly j, ...⟩ ⟨poly (finRotate k j), ...⟩`; and
3. `Mpos = liftBodySetLeft hi (poly.hull ℝ)` and
   `Mneg = liftBodySetLeft hi (closure ((K : Set _) \ poly.hull ℝ)) ∪ Set.range (inr hi hi)` are
   closed, satisfy `Mpos ∪ Mneg = Set.univ`, and satisfy
   `Mpos ∩ Mneg = liftBodySetLeft hi (poly.boundary ℝ)`. -/
theorem isJordanCurve_and_halfPartition_inscribedPolygon
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    {i : frontier (K : Set (EuclideanSpace ℝ (Fin 2))) → (K : Set (EuclideanSpace ℝ (Fin 2)))}
    [Nonempty (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))]
    (hi : Isometry i)
    (hi_val : ∀ z : frontier (K : Set (EuclideanSpace ℝ (Fin 2))),
      (i z : EuclideanSpace ℝ (Fin 2)) = z.1)
    {k : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) k}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (hverts : ∀ j : Fin k, poly j ∈ (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    let C := liftBodySetLeft hi (poly.boundary ℝ)
    let Mpos := liftBodySetLeft hi (poly.hull ℝ)
    let Mneg :=
      liftBodySetLeft hi (closure ((K : Set (EuclideanSpace ℝ (Fin 2))) \ poly.hull ℝ)) ∪
        Set.range (inr hi hi)
    poly.hull ℝ ⊆ (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
      TauCeti.IsJordanCurve C ∧
      IsClosed Mpos ∧ IsClosed Mneg ∧
      Mpos ∪ Mneg = Set.univ ∧
      Mpos ∩ Mneg = C := by
  have : CompleteSpace (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isClosed_frontier.completeSpace_coe
  intro C Mpos Mneg
  have hhull_sub : poly.hull ℝ ⊆ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine convexHull_min ?_ K.convex
    rintro _ ⟨j, rfl⟩
    exact hverts j
  have hfr_eq_bdry : frontier (poly.hull ℝ) = poly.boundary ℝ :=
    hconv.frontier_hull_eq_boundary
  have hhull_closed : IsClosed (poly.hull ℝ) := by
    rw [hconv.hull_eq_iInter_closedEdgeHalfPlane]
    exact isClosed_iInter fun j ↦ poly.isClosed_closedEdgeHalfPlane stdPlaneOrientation j
  have hbdry_sub : poly.boundary ℝ ⊆ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hfr_eq_bdry]
    exact hhull_closed.frontier_subset.trans hhull_sub
  -- 1. `TauCeti.IsJordanCurve C` via subtype homeomorphism `poly.boundary ℝ ≃ₜ Circle`
  have hJordan : TauCeti.IsJordanCurve C := by
    obtain ⟨e⟩ := TauCeti.isJordanCurve_iff.mp hconv.isJordanCurve_boundary
    let ψ : Circle → MetricGlue hi hi := fun z ↦
      inl hi hi ⟨(e.symm z).1, hbdry_sub (e.symm z).2⟩
    have hψ_cont : Continuous ψ :=
      (isometry_inl hi hi).continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp e.symm.continuous) _)
    have hψ_inj : Function.Injective ψ := by
      intro z₁ z₂ heq
      have hsub := (isometry_inl hi hi).injective heq
      have hval : (e.symm z₁).1 = (e.symm z₂).1 := Subtype.mk.inj hsub
      exact e.symm.injective (Subtype.ext hval)
    have hrange_eq : ψ '' (Set.univ : Set Circle) = C := by
      ext p
      simp only [mem_image, mem_univ, true_and, C, mem_liftBodySetLeft_iff, ψ]
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨⟨(e.symm z).1, hbdry_sub (e.symm z).2⟩, (e.symm z).2, rfl⟩
      · rintro ⟨x, hx_bdry, rfl⟩
        refine ⟨e ⟨x.1, hx_bdry⟩, ?_⟩
        simp only [Homeomorph.symm_apply_apply]
    have huniv_jordan : TauCeti.IsJordanCurve (Set.univ : Set Circle) :=
      TauCeti.isJordanCurve_iff.mpr ⟨Homeomorph.Set.univ Circle⟩
    rw [← hrange_eq]
    exact huniv_jordan.image hψ_cont.continuousOn hψ_inj.injOn
  -- 2. Closedness of `Mpos` and `Mneg`
  have hMpos_closed : IsClosed Mpos := isClosed_liftBodySetLeft hi isClosed_frontier hhull_closed
  have hMneg_closed : IsClosed Mneg := by
    have h1 : IsClosed (liftBodySetLeft hi
        (closure ((K : Set (EuclideanSpace ℝ (Fin 2))) \ poly.hull ℝ))) :=
      isClosed_liftBodySetLeft hi isClosed_frontier isClosed_closure
    have hK_cpt : CompactSpace (K : Set (EuclideanSpace ℝ (Fin 2))) :=
      isCompact_iff_compactSpace.mp K.isCompact
    have h2 : IsClosed (Set.range (inr hi hi)) :=
      (isCompact_range (isometry_inr hi hi).continuous).isClosed
    exact h1.union h2
  -- 3. `Mpos ∪ Mneg = Set.univ`
  have hunion : Mpos ∪ Mneg = Set.univ := by
    ext p
    simp only [mem_univ, iff_true, Mpos, Mneg, mem_union]
    induction p using ind with
    | hl x =>
      by_cases hx_hull : x.1 ∈ poly.hull ℝ
      · exact Or.inl ⟨x, hx_hull, rfl⟩
      · exact Or.inr (Or.inl ⟨x, subset_closure ⟨x.2, hx_hull⟩, rfl⟩)
    | hr y => exact Or.inr (Or.inr ⟨y, rfl⟩)
  -- 4. `Mpos ∩ Mneg = C`
  have hinter : Mpos ∩ Mneg = C := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨⟨x, hx_hull, rfl⟩, hp_neg⟩
      dsimp only [C]
      rw [← hfr_eq_bdry]
      refine ⟨x, ⟨subset_closure hx_hull, ?_⟩, rfl⟩
      intro hx_int
      rcases hp_neg with ⟨y, hy_cl, heq⟩ | ⟨y, heq⟩
      · have hxy : x = y := (isometry_inl hi hi).injective heq.symm
        subst hxy
        have hsub_compl : closure ((K : Set (EuclideanSpace ℝ (Fin 2))) \ poly.hull ℝ) ⊆
            closure ((poly.hull ℝ)ᶜ) := closure_mono fun z hz ↦ hz.2
        have hnot_int : x.1 ∉ interior (poly.hull ℝ) := by
          rw [interior_eq_compl_closure_compl, Set.mem_compl_iff, not_not]
          exact hsub_compl hy_cl
        exact hnot_int hx_int
      · obtain ⟨z_fr, hz1, _⟩ := (inl_eq_inr_iff hi hi x y).mp heq.symm
        have hx_frK : x.1 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := by
          have hv : x.1 = z_fr.1 := by rw [← hz1, hi_val]
          exact hv ▸ z_fr.2
        exact hx_frK.2 (interior_mono hhull_sub hx_int)
    · rintro p ⟨x, hx_bdry, rfl⟩
      have hx_fr : x.1 ∈ frontier (poly.hull ℝ) := hfr_eq_bdry.symm ▸ hx_bdry
      have hx_hull : x.1 ∈ poly.hull ℝ := hhull_closed.frontier_subset hx_fr
      refine ⟨⟨x, hx_hull, rfl⟩, ?_⟩
      by_cases hx_frK : x.1 ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2)))
      · right
        have hix : i ⟨x.1, hx_frK⟩ = x := Subtype.ext (hi_val ⟨x.1, hx_frK⟩)
        refine ⟨x, ?_⟩
        simpa only [hix] using (inl_map_eq_inr_map hi hi ⟨x.1, hx_frK⟩).symm
      · left
        have hx_intK : x.1 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) := by
          by_contra hnot_intK
          exact hx_frK ⟨subset_closure x.2, hnot_intK⟩
        have hx_cl_compl : x.1 ∈ closure ((poly.hull ℝ)ᶜ) := by
          have hnot : x.1 ∉ interior (poly.hull ℝ) := hx_fr.2
          rwa [interior_eq_compl_closure_compl, Set.mem_compl_iff, not_not] at hnot
        refine ⟨x, mem_closure_iff_nhds.mpr fun U hU ↦ ?_, rfl⟩
        have hU_int : U ∩ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∈ 𝓝 x.1 :=
          Filter.inter_mem hU (IsOpen.mem_nhds isOpen_interior hx_intK)
        obtain ⟨w, ⟨hwU, hw_intK⟩, hw_compl⟩ :=
          mem_closure_iff_nhds.mp hx_cl_compl _ hU_int
        exact ⟨w, hwU, interior_subset hw_intK, hw_compl⟩
  exact ⟨hhull_sub, hJordan, hMpos_closed, hMneg_closed, hunion, hinter⟩

end InscribedPolygonPartition

end PaperLib.Metric.MetricGlue
