module

public import PaperLib.Geometry.Euclidean.UnitCirclePolygon
public import PaperLib.Geometry.EuclideanConeSurface.PlanarDoubleSphere

/-!
# Inscribed Regular Sub-Polygon Quasigeodesics on Doubly-Covered Unit-Circle Polygons

This module proves that on the metric double `PolyhedralSurface.PlanarBodyDouble K₂` of any
strictly positively convex unit-circle $n$-gon whose first $k \ge 3$ vertices form the inscribed
regular $k$-gon at angles $2\pi j / k$ ($0 \le j < k$), the lifted front-sheet boundary of the
inscribed regular $k$-gon transports across any global isometry `f : PlanarBodyDouble K₂ ≃ᵢ P` to
a `PolyhedralSurface.SimpleClosedQuasigeodesic P` passing through precisely $k$ vertices with both
left and right sector angles strictly less than $\pi$ at every vertex, under standard Lean axioms:

1. **Exact inscribed-angle formula for unit-circle polygons**:
   - Using the complex chord identity
     $e^{i\beta} - e^{i\alpha} = 2\sin\bigl(\frac{\beta - \alpha}{2}\bigr)
     e^{i(\frac{\alpha+\beta}{2} + \frac{\pi}{2})}$, we compute the exact outgoing chord direction
     and interior angle $\pi - \frac{\Delta_{\mathrm{prev}} + \Delta_{\mathrm{next}}}{2}$ at every
     vertex of `PaperLib.Polygon.ofUnitCircleAngles φ`.
2. **Local cone-sector charts along the inscribed regular $k$-gon**:
   - At each of the $k$ shared vertices, the inscribed regular $k$-gon cuts out a front-sheet
     sub-sector of opening $\alpha_k = \pi - \frac{2\pi}{k} < \pi$ inside the boundary wedge of
     the ambient $n$-gon, yielding complementary sector angle $\beta_j = 2\theta_j - \alpha_k < \pi$
     via `hasConeSectorAngles_frontSubsector_at_boundary`.
   - Along shared boundary open edges, both polygons share the same local half-disk
     ($\alpha = \beta = \pi$); along the closing interior diagonal when $k < n$, the edge lies in
     `interior K₂` and pulls back via `exists_interior_coneChart_left` to complementary half-disks
     ($\alpha = \beta = \pi$).
3. **Simple closed quasigeodesic construction (`exists_regularSubgon_quasigeodesic`)**:
   - Combines `PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_inscribedPolygon`,
     lifted geodesic chord segments `PaperLib.Metric.MetricGlue.bodyChordArcLeft`, vertex
     separation along the closing edge of the regular $k$-gon, and the half-surface Gauss--Bonnet
     sum $\sum_{j=0}^{k-1} \frac{2\pi}{k} = 2\pi$.

## Main declarations

- `PolyhedralSurface.PlanarBodyDouble.exists_regularSubgon_quasigeodesic`
- `PolyhedralSurface.PlanarBodyDouble.exists_cosphericalSubgon_quasigeodesic`
-/

public section

universe u

open Set Metric Topology
open scoped RealInnerProductSpace EuclideanGeometry

namespace PolyhedralSurface.PlanarBodyDouble

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Complex Chord Directions and Inscribed-Angle Formula for Unit-Circle Polygons -/

private lemma planeToComplexL2_ofUnitCircleAngles {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) :
    EuclideanGeometry.planeToComplexL2 (PaperLib.Polygon.ofUnitCircleAngles φ i) =
      Complex.exp ((φ i : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp [EuclideanGeometry.planeToComplexL2_re, PaperLib.Polygon.ofUnitCircleAngles_apply,
      Complex.exp_ofReal_mul_I_re]
  · simp [EuclideanGeometry.planeToComplexL2_im, PaperLib.Polygon.ofUnitCircleAngles_apply,
      Complex.exp_ofReal_mul_I_im]

private lemma exp_sub_exp_mul_I (α β : ℝ) :
    Complex.exp ((β : ℂ) * Complex.I) - Complex.exp ((α : ℂ) * Complex.I) =
      (2 * Real.sin ((β - α) / 2) : ℝ) •
        Complex.exp ((((α + β) / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  set m : ℝ := (α + β) / 2
  set d : ℝ := (β - α) / 2
  have hβ : β = m + d := by dsimp [m, d]; ring
  have hα : α = m - d := by dsimp [m, d]; ring
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.cos_add_pi_div_two]
    rw [hβ, hα, Real.cos_add, Real.cos_sub]
    ring
  · simp only [Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Real.sin_add_pi_div_two]
    rw [hβ, hα, Real.sin_add, Real.sin_sub]
    ring

private lemma exp_add_two_pi_mul_I (x : ℝ) :
    Complex.exp (((x + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

private lemma exp_sub_two_pi_mul_I (x : ℝ) :
    Complex.exp (((x - 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((x : ℂ) * Complex.I) := by
  have h := exp_add_two_pi_mul_I (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  exact h.symm

private lemma unitDir_arg_add {r γ φ : ℝ} (hr : 0 < r) :
    let z : ℂ := r • Complex.exp ((γ : ℂ) * Complex.I)
    WithLp.toLp 2 ![Real.cos (z.arg + φ), Real.sin (z.arg + φ)] =
      WithLp.toLp 2 ![Real.cos (γ + φ), Real.sin (γ + φ)] := by
  intro z
  have hnorm_exp : ‖Complex.exp ((γ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I γ
  have hnorm_z : ‖z‖ = r := by
    simp only [z, norm_smul, Real.norm_of_nonneg hr.le, hnorm_exp, mul_one]
  have hexp_arg : Complex.exp ((z.arg : ℂ) * Complex.I) = Complex.exp ((γ : ℂ) * Complex.I) := by
    have hmul : (r : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) =
        (r : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) := by
      have h1 := Complex.norm_mul_exp_arg_mul_I z
      rw [hnorm_z] at h1
      simpa [z, Complex.real_smul] using h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hmul
  have hexp_shift : Complex.exp (((z.arg + φ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((γ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add,
      Complex.exp_add, hexp_arg]
  have hcos : Real.cos (z.arg + φ) = Real.cos (γ + φ) := by
    have hre := congrArg Complex.re hexp_shift
    simpa only [Complex.exp_ofReal_mul_I_re] using hre
  have hsin : Real.sin (z.arg + φ) = Real.sin (γ + φ) := by
    have him := congrArg Complex.im hexp_shift
    simpa only [Complex.exp_ofReal_mul_I_im] using him
  rw [hcos, hsin]

private noncomputable def nextGap {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 + 1 < m then φ (finRotate m i) - φ i else φ (finRotate m i) + 2 * Real.pi - φ i

private noncomputable def prevGap {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) : ℝ :=
  if 0 < i.1 then φ i - φ ((finRotate m).symm i)
  else φ i + 2 * Real.pi - φ ((finRotate m).symm i)

private lemma finRotate_val_of_lt {m : ℕ} (i : Fin m) (h : i.1 + 1 < m) :
    (finRotate m i).1 = i.1 + 1 := by
  have hc := Fin.coe_finRotate_eq_ite i
  have hne : i.1 + 1 ≠ m := by omega
  simpa [hne] using hc

private lemma finRotate_val_of_last {m : ℕ} (i : Fin m) (h : i.1 + 1 = m) :
    (finRotate m i).1 = 0 := by
  have hc := Fin.coe_finRotate_eq_ite i
  simpa [h] using hc

private lemma finRotate_symm_val_of_pos {m : ℕ} (i : Fin m) (h : 0 < i.1) :
    ((finRotate m).symm i).1 = i.1 - 1 := by
  let prev : Fin m := ⟨i.1 - 1, by omega⟩
  have hrot : finRotate m prev = i := by
    apply Fin.ext
    rw [finRotate_val_of_lt prev (by dsimp [prev]; omega)]
    dsimp [prev]; omega
  have hsymm : (finRotate m).symm i = prev := (Equiv.symm_apply_eq (finRotate m)).mpr hrot.symm
  rw [hsymm]

private lemma finRotate_symm_val_of_zero {m : ℕ} (i : Fin m) (h : i.1 = 0) :
    ((finRotate m).symm i).1 = m - 1 := by
  let last : Fin m := ⟨m - 1, by omega⟩
  have hrot : finRotate m last = i := by
    apply Fin.ext
    rw [finRotate_val_of_last last (by dsimp [last]; omega), h]
  have hsymm : (finRotate m).symm i = last := (Equiv.symm_apply_eq (finRotate m)).mpr hrot.symm
  rw [hsymm]

private lemma nextGap_pos_and_lt {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (hIco : ∀ j : Fin m, 0 ≤ φ j ∧ φ j < 2 * Real.pi) (i : Fin m) :
    0 < nextGap φ i ∧ nextGap φ i < 2 * Real.pi := by
  dsimp [nextGap]
  split_ifs with hlt
  · have hlt_fin : i < finRotate m i := by
      change i.1 < (finRotate m i).1
      rw [finRotate_val_of_lt i hlt]; omega
    exact ⟨sub_pos.mpr (hmono hlt_fin), by linarith [(hIco i).1, (hIco (finRotate m i)).2]⟩
  · have hlast : i.1 + 1 = m := by omega
    have hgt_fin : finRotate m i < i := by
      change (finRotate m i).1 < i.1
      rw [finRotate_val_of_last i hlast]; omega
    exact ⟨by linarith [(hIco (finRotate m i)).1, (hIco i).2],
      by linarith [hmono hgt_fin]⟩

private lemma prevGap_pos_and_lt {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (hIco : ∀ j : Fin m, 0 ≤ φ j ∧ φ j < 2 * Real.pi) (i : Fin m) :
    0 < prevGap φ i ∧ prevGap φ i < 2 * Real.pi := by
  dsimp [prevGap]
  split_ifs with hpos
  · have hlt_fin : (finRotate m).symm i < i := by
      change ((finRotate m).symm i).1 < i.1
      rw [finRotate_symm_val_of_pos i hpos]; omega
    exact ⟨sub_pos.mpr (hmono hlt_fin), by linarith [(hIco ((finRotate m).symm i)).1, (hIco i).2]⟩
  · have hzero : i.1 = 0 := by omega
    have hgt_fin : i < (finRotate m).symm i := by
      change i.1 < ((finRotate m).symm i).1
      rw [finRotate_symm_val_of_zero i hzero]; omega
    exact ⟨by linarith [(hIco i).1, (hIco ((finRotate m).symm i)).2],
      by linarith [hmono hgt_fin]⟩

private lemma prevGap_add_nextGap_lt_two_pi {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (hIco : ∀ j : Fin m, 0 ≤ φ j ∧ φ j < 2 * Real.pi) (i : Fin m) :
    prevGap φ i + nextGap φ i < 2 * Real.pi := by
  dsimp [prevGap, nextGap]
  split_ifs with hpos hlt hlt2
  · have h1 : (finRotate m).symm i < finRotate m i := by
      change ((finRotate m).symm i).1 < (finRotate m i).1
      rw [finRotate_symm_val_of_pos i hpos, finRotate_val_of_lt i hlt]; omega
    linarith [(hIco ((finRotate m).symm i)).1, (hIco (finRotate m i)).2, hmono h1]
  · have hlast : i.1 + 1 = m := by omega
    have h1 : finRotate m i < (finRotate m).symm i := by
      change (finRotate m i).1 < ((finRotate m).symm i).1
      rw [finRotate_val_of_last i hlast, finRotate_symm_val_of_pos i hpos]; omega
    linarith [hmono h1]
  · have hzero : i.1 = 0 := by omega
    have h1 : finRotate m i < (finRotate m).symm i := by
      change (finRotate m i).1 < ((finRotate m).symm i).1
      rw [finRotate_val_of_lt i hlt2, finRotate_symm_val_of_zero i hzero]; omega
    linarith [hmono h1]
  · omega

private lemma outVec_ofUnitCircleAngles {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) :
    EuclideanGeometry.planeToComplexL2
        (PaperLib.Polygon.ofUnitCircleAngles φ (finRotate m i) -
          PaperLib.Polygon.ofUnitCircleAngles φ i) =
      (2 * Real.sin (nextGap φ i / 2) : ℝ) •
        Complex.exp ((((φ i + nextGap φ i / 2 + Real.pi / 2 : ℝ) : ℂ)) * Complex.I) := by
  rw [map_sub, planeToComplexL2_ofUnitCircleAngles, planeToComplexL2_ofUnitCircleAngles]
  have hrot_exp : Complex.exp ((φ (finRotate m i) : ℂ) * Complex.I) =
      Complex.exp (((φ i + nextGap φ i : ℝ) : ℂ) * Complex.I) := by
    dsimp [nextGap]
    split_ifs
    · congr 2; push_cast; ring
    · rw [show φ i + (φ (finRotate m i) + 2 * Real.pi - φ i) =
        φ (finRotate m i) + 2 * Real.pi by ring, exp_add_two_pi_mul_I]
  rw [hrot_exp, exp_sub_exp_mul_I]
  have h1 : (φ i + nextGap φ i - φ i) / 2 = nextGap φ i / 2 := by ring
  have h2 : (φ i + (φ i + nextGap φ i)) / 2 + Real.pi / 2 =
      φ i + nextGap φ i / 2 + Real.pi / 2 := by ring
  rw [h1, h2]

private lemma inVec_ofUnitCircleAngles {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) :
    EuclideanGeometry.planeToComplexL2
        (PaperLib.Polygon.ofUnitCircleAngles φ ((finRotate m).symm i) -
          PaperLib.Polygon.ofUnitCircleAngles φ i) =
      (2 * Real.sin (prevGap φ i / 2) : ℝ) •
        Complex.exp ((((φ i - prevGap φ i / 2 + 3 * Real.pi / 2 : ℝ) : ℂ)) * Complex.I) := by
  rw [map_sub, planeToComplexL2_ofUnitCircleAngles, planeToComplexL2_ofUnitCircleAngles]
  have hprev_exp : Complex.exp ((φ ((finRotate m).symm i) : ℂ) * Complex.I) =
      Complex.exp (((φ i - prevGap φ i : ℝ) : ℂ) * Complex.I) := by
    dsimp [prevGap]
    split_ifs
    · congr 2; push_cast; ring
    · rw [show φ i - (φ i + 2 * Real.pi - φ ((finRotate m).symm i)) =
        φ ((finRotate m).symm i) - 2 * Real.pi by ring, exp_sub_two_pi_mul_I]
  rw [hprev_exp]
  have hneg : Complex.exp (((φ i - prevGap φ i : ℝ) : ℂ) * Complex.I) -
      Complex.exp ((φ i : ℂ) * Complex.I) =
      -(Complex.exp ((φ i : ℂ) * Complex.I) -
        Complex.exp (((φ i - prevGap φ i : ℝ) : ℂ) * Complex.I)) := by ring
  rw [hneg, exp_sub_exp_mul_I]
  have h1 : (φ i - (φ i - prevGap φ i)) / 2 = prevGap φ i / 2 := by ring
  have h2 : (φ i - prevGap φ i + φ i) / 2 + Real.pi / 2 =
      φ i - prevGap φ i / 2 + Real.pi / 2 := by ring
  rw [h1, h2, ← smul_neg]
  congr 1
  have hpi : (((φ i - prevGap φ i / 2 + 3 * Real.pi / 2 : ℝ) : ℂ)) * Complex.I =
      (((φ i - prevGap φ i / 2 + Real.pi / 2 : ℝ) : ℂ)) * Complex.I +
        (Real.pi : ℂ) * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma interiorAngle_ofUnitCircleAngles {m : ℕ} (hm : 3 ≤ m) {φ : Fin m → ℝ}
    (hmono : StrictMono φ) (hIco : ∀ j : Fin m, 0 ≤ φ j ∧ φ j < 2 * Real.pi) (i : Fin m) :
    ((PaperLib.Polygon.ofUnitCircleAngles φ).map
        EuclideanGeometry.planeToComplexL2).interiorAngle i =
      Real.pi - (prevGap φ i + nextGap φ i) / 2 := by
  have hnext := nextGap_pos_and_lt hm hmono hIco i
  have hprev := prevGap_pos_and_lt hm hmono hIco i
  have hsum := prevGap_add_nextGap_lt_two_pi hm hmono hIco i
  have hr1 : 0 < 2 * Real.sin (nextGap φ i / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hnext.1]) (by linarith [hnext.2]))
  have hr2 : 0 < 2 * Real.sin (prevGap φ i / 2) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hprev.1]) (by linarith [hprev.2]))
  have hout : ((PaperLib.Polygon.ofUnitCircleAngles φ).map
      EuclideanGeometry.planeToComplexL2).outVec i =
      (2 * Real.sin (nextGap φ i / 2) : ℝ) •
        Complex.exp ((((φ i + nextGap φ i / 2 + Real.pi / 2 : ℝ) : ℂ)) * Complex.I) := by
    rw [Polygon.outVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub]
    exact outVec_ofUnitCircleAngles φ i
  have hin : ((PaperLib.Polygon.ofUnitCircleAngles φ).map
      EuclideanGeometry.planeToComplexL2).inVec i =
      (2 * Real.sin (prevGap φ i / 2) : ℝ) •
        Complex.exp ((((φ i - prevGap φ i / 2 + 3 * Real.pi / 2 : ℝ) : ℂ)) * Complex.I) := by
    rw [Polygon.inVec_def, Polygon.map_apply, Polygon.map_apply, ← map_sub]
    exact inVec_ofUnitCircleAngles φ i
  rw [Polygon.interiorAngle_def, hout, hin, Polygon.ccwAngle_smul hr1 hr2]
  set u : ℂ := Complex.exp ((((φ i + nextGap φ i / 2 + Real.pi / 2 : ℝ) : ℂ)) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hrel : Complex.exp ((((φ i - prevGap φ i / 2 + 3 * Real.pi / 2 : ℝ) : ℂ)) * Complex.I) =
      (1 : ℝ) • (u * Complex.exp (((Real.pi - (prevGap φ i + nextGap φ i) / 2 : ℝ) : ℂ) *
        Complex.I)) := by
    rw [one_smul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrel]
  exact Polygon.ccwAngle_smul_mul_exp hu_ne one_pos (by linarith) (by linarith [hnext.1, hprev.1])

/-! ### 2. Unit-Circle Norm Separation, Interior Diagonals, and Wedge Shrinking -/

private lemma norm_ofUnitCircleAngles {m : ℕ} (φ : Fin m → ℝ) (i : Fin m) :
    ‖PaperLib.Polygon.ofUnitCircleAngles φ i‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PaperLib.Polygon.ofUnitCircleAngles_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma norm_lt_one_of_mem_openSegment_unit {u v x : E2}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v) (hx : x ∈ openSegment ℝ u v) : ‖x‖ < 1 := by
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  have hinner_lt : ⟪u, v⟫ < 1 := by
    have hle : ⟪u, v⟫ ≤ 1 := by
      calc ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
        _ = 1 := by rw [hu, hv, mul_one]
    refine lt_of_le_of_ne hle fun heq ↦ huv ?_
    have hsq : ‖u - v‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hu, hv, heq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  have hsq : ‖a • u + b • v‖ ^ 2 < 1 ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, hu, hv, inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real, mul_one]
    have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    nlinarith [mul_pos ha hb]
  nlinarith [norm_nonneg (a • u + b • v)]

private lemma openSegment_subset_interior_hull_of_nonadjacent {m : ℕ}
    {poly : Polygon E2 m} (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁) (h1 : finRotate m i₀ ≠ i₁) (h2 : finRotate m i₁ ≠ i₀)
    {x : E2} (hx : x ∈ openSegment ℝ (poly i₀) (poly i₁)) : x ∈ interior (poly.hull ℝ) := by
  rw [hconv.interior_hull_eq_iInter_openEdgeHalfPlane, Set.mem_iInter]
  rcases hx with ⟨a, b, ha, hb, hab, rfl⟩
  intro j
  rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub]
  have hlin : a • poly i₀ + b • poly i₁ - poly j =
      a • (poly i₀ - poly j) + b • (poly i₁ - poly j) := by
    have h1' : (a + b) • poly j = poly j := by rw [hab, one_smul]
    rw [add_smul] at h1'
    calc a • poly i₀ + b • poly i₁ - poly j
        = a • poly i₀ + b • poly i₁ - (a • poly j + b • poly j) := by rw [h1']
      _ = a • (poly i₀ - poly j) + b • (poly i₁ - poly j) := by rw [smul_sub, smul_sub]; abel
  rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h0_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j)
      (poly i₀ - poly j) := by
    have hm := (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
      (Polygon.apply_mem_hull ℝ poly i₀))
    have hj := Set.mem_iInter.mp hm j
    rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hj
  have h1_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly.edgeVec j)
      (poly i₁ - poly j) := by
    have hm := (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv.isWeaklyPosConvex
      (Polygon.apply_mem_hull ℝ poly i₁))
    have hj := Set.mem_iInter.mp hm j
    rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hj
  by_cases h0 : i₀ ≠ j ∧ i₀ ≠ finRotate m j
  · have hpos := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i₀ h0.1 h0.2
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hpos
    nlinarith [mul_pos ha hpos, mul_nonneg hb.le h1_nn]
  · have h1' : i₁ ≠ j ∧ i₁ ≠ finRotate m j := by
      push Not at h0
      by_cases hi₀j : i₀ = j
      · subst hi₀j; exact ⟨hne.symm, h1.symm⟩
      · have hi₀r : i₀ = finRotate m j := h0 hi₀j
        refine ⟨fun h ↦ h2 (h ▸ hi₀r.symm), fun h ↦ hne (hi₀r.trans h.symm)⟩
    have hpos := (Polygon.isStrictlyPosConvex_iff.mp hconv).2 j i₁ h1'.1 h1'.2
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hpos
    nlinarith [mul_nonneg ha.le h0_nn, mul_pos hb hpos]

private lemma wedge_shrink_radius {S : Set E2} {p : E2} {R₀ R : ℝ} (hR : R ≤ R₀)
    {P : E2 → Prop}
    (hS : S ∩ Metric.closedBall p R₀ = {x ∈ Metric.closedBall p R₀ | P x}) :
    S ∩ Metric.closedBall p R = {x ∈ Metric.closedBall p R | P x} := by
  ext x
  constructor
  · rintro ⟨hxS, hxR⟩
    have hxR₀ : x ∈ Metric.closedBall p R₀ := Metric.closedBall_subset_closedBall hR hxR
    have hmem : x ∈ S ∩ Metric.closedBall p R₀ := ⟨hxS, hxR₀⟩
    rw [hS] at hmem
    exact ⟨hxR, hmem.2⟩
  · rintro ⟨hxR, hxP⟩
    have hxR₀ : x ∈ Metric.closedBall p R₀ := Metric.closedBall_subset_closedBall hR hxR
    have hmem : x ∈ {y ∈ Metric.closedBall p R₀ | P y} := ⟨hxR₀, hxP⟩
    rw [← hS] at hmem
    exact ⟨hmem.1, hxR⟩

private lemma areaForm_eq_inner_perpVec2 (u w : E2) :
    EuclideanGeometry.stdPlaneOrientation.areaForm u w = ⟪w, EuclideanGeometry.rot90 u⟫ := by
  rw [EuclideanGeometry.stdPlaneOrientation_areaForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, EuclideanGeometry.rot90_apply_zero,
    EuclideanGeometry.rot90_apply_one]
  ring

private lemma trig_det_unit_circle_local (α β γ : ℝ) :
    (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
      (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2) := by
  have lhs_eq :
      (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
        Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [lhs_eq]
  set u := (β - α) / 2
  set v := (γ - β) / 2
  have h1 : β - α = 2 * u := by dsimp [u]; ring
  have h2 : γ - β = 2 * v := by dsimp [v]; ring
  have h3 : γ - α = 2 * (u + v) := by dsimp [u, v]; ring
  have h4 : (γ - α) / 2 = u + v := by dsimp [u, v]; ring
  rw [h4, h1, h2, h3, Real.sin_two_mul u, Real.sin_two_mul v, Real.sin_two_mul (u + v),
    Real.sin_add, Real.cos_add]
  linear_combination
    -2 * Real.sin u * Real.cos u * Real.sin_sq_add_cos_sq v -
      2 * Real.sin v * Real.cos v * Real.sin_sq_add_cos_sq u

/-! ### 3. Regular Sub-Polygon Angular Gaps and Vertex Separation -/

private lemma reg_gap_eq {k : ℕ} (hk : 3 ≤ k) {φ : Fin k → ℝ}
    (hφ : ∀ j : Fin k, φ j = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)) (j : Fin k) :
    nextGap φ j = 2 * Real.pi / (k : ℝ) ∧ prevGap φ j = 2 * Real.pi / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  constructor
  · dsimp [nextGap]
    split_ifs with hlt
    · rw [hφ (finRotate k j), hφ j, finRotate_val_of_lt j hlt, Nat.cast_add, Nat.cast_one]
      field_simp [hk_pos.ne']; ring
    · have hlast : j.1 + 1 = k := by omega
      rw [hφ (finRotate k j), hφ j, finRotate_val_of_last j hlast]
      have hj_cast : (j.1 : ℝ) = (k : ℝ) - 1 := by
        have : j.1 = k - 1 := by omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hj_cast, Nat.cast_zero]
      field_simp [hk_pos.ne']; ring
  · dsimp [prevGap]
    split_ifs with hpos
    · rw [hφ j, hφ ((finRotate k).symm j), finRotate_symm_val_of_pos j hpos,
        Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hk_pos.ne']; ring
    · have hzero : j.1 = 0 := by omega
      rw [hφ j, hφ ((finRotate k).symm j), finRotate_symm_val_of_zero j hzero, hzero,
        Nat.cast_zero, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp [hk_pos.ne']; ring

private lemma ambient_gaps_at_subgon_vertex {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIco : ∀ i : Fin n, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hreg : ∀ j : Fin k, θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))
    (j : Fin k) :
    let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
    prevGap θ i ≤ 2 * Real.pi / (k : ℝ) ∧
    nextGap θ i ≤ 2 * Real.pi / (k : ℝ) ∧
    2 * Real.pi / (k : ℝ) < prevGap θ i + nextGap θ i ∧
    (j.1 + 1 < k ∨ k = n → nextGap θ i = 2 * Real.pi / (k : ℝ)) ∧
    (j.1 + 1 = k → prevGap θ i = 2 * Real.pi / (k : ℝ)) := by
  intro i
  have hi_val : i.1 = j.1 := rfl
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn3 : 3 ≤ n := le_trans hk hkn
  have hnext_pos : 0 < nextGap θ i := (nextGap_pos_and_lt hn3 hmono hIco i).1
  have hprev_pos : 0 < prevGap θ i := (prevGap_pos_and_lt hn3 hmono hIco i).1
  have hnext_eq_of : j.1 + 1 < k ∨ k = n → nextGap θ i = 2 * Real.pi / (k : ℝ) := by
    intro hcond
    dsimp [nextGap]
    split_ifs with hlt
    · have hrot_lt : (finRotate n i).1 < k := by
        rw [finRotate_val_of_lt i hlt]
        rcases hcond with h1 | rfl <;> omega
      have h1 := hreg ⟨(finRotate n i).1, hrot_lt⟩
      have h2 := hreg j
      have hfin_eq : (⟨(finRotate n i).1, lt_of_lt_of_le hrot_lt hkn⟩ : Fin n) = finRotate n i :=
        Fin.ext rfl
      rw [hfin_eq] at h1
      rw [h1, h2, finRotate_val_of_lt i hlt, hi_val, Nat.cast_add, Nat.cast_one]
      field_simp [hk_pos.ne']; ring
    · have hlast : i.1 + 1 = n := by omega
      have hkn_eq : k = n := by rcases hcond with h1 | rfl <;> omega
      have h0 := hreg ⟨0, by omega⟩
      have hfin0 : (⟨0, lt_of_lt_of_le (by omega : 0 < k) hkn⟩ : Fin n) = finRotate n i := by
        apply Fin.ext; exact (finRotate_val_of_last i hlast).symm
      rw [hfin0] at h0
      rw [h0, hreg j]
      have hj_cast : (j.1 : ℝ) = (k : ℝ) - 1 := by
        have : j.1 = k - 1 := by omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hj_cast, Nat.cast_zero]
      field_simp [hk_pos.ne']; ring
  have hprev_eq_of_pos : 0 < j.1 → prevGap θ i = 2 * Real.pi / (k : ℝ) := by
    intro hj_pos
    have hi_pos : 0 < i.1 := hj_pos
    dsimp [prevGap]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hi_pos h]
    have hsymm_lt : ((finRotate n).symm i).1 < k := by
      rw [finRotate_symm_val_of_pos i hi_pos]; omega
    have h1 := hreg ⟨((finRotate n).symm i).1, hsymm_lt⟩
    have hfin_eq : (⟨((finRotate n).symm i).1, lt_of_lt_of_le hsymm_lt hkn⟩ : Fin n) =
        (finRotate n).symm i := Fin.ext rfl
    rw [hfin_eq] at h1
    rw [hreg j, h1, finRotate_symm_val_of_pos i hi_pos, hi_val,
      Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hk_pos.ne']; ring
  have hprev_le : prevGap θ i ≤ 2 * Real.pi / (k : ℝ) := by
    by_cases hj0 : 0 < j.1
    · exact (hprev_eq_of_pos hj0).le
    · have hj_eq : j.1 = 0 := by omega
      dsimp [prevGap]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
      have h0 : θ i = 0 := by
        rw [hreg j, hj_eq, Nat.cast_zero]; ring
      have hkm1_le : (⟨k - 1, by omega⟩ : Fin n) ≤ (finRotate n).symm i := by
        change k - 1 ≤ ((finRotate n).symm i).1
        rw [finRotate_symm_val_of_zero i (by omega)]; omega
      have hθ_km1 : θ ⟨k - 1, by omega⟩ ≤ θ ((finRotate n).symm i) := hmono.monotone hkm1_le
      have hkm1_val : θ ⟨k - 1, by omega⟩ = 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) := by
        have h := hreg ⟨k - 1, by omega⟩
        rw [Nat.cast_sub (by omega), Nat.cast_one] at h
        exact h
      have hsum : 2 * Real.pi - 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) =
          2 * Real.pi / (k : ℝ) := by field_simp [hk_pos.ne']; ring
      linarith
  have hnext_le : nextGap θ i ≤ 2 * Real.pi / (k : ℝ) := by
    by_cases hcond : j.1 + 1 < k ∨ k = n
    · exact (hnext_eq_of hcond).le
    · push Not at hcond
      have hlt_n : i.1 + 1 < n := by omega
      dsimp [nextGap]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt_n h]
      have hj_cast : (j.1 : ℝ) = (k : ℝ) - 1 := by
        have : j.1 = k - 1 := by omega
        rw [this, Nat.cast_sub (by omega), Nat.cast_one]
      have hθi : θ i = 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) := by
        rw [hreg j, hj_cast]
      have hlt2pi : θ (finRotate n i) < 2 * Real.pi := (hIco (finRotate n i)).2
      have hsum : 2 * Real.pi - 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) =
          2 * Real.pi / (k : ℝ) := by field_simp [hk_pos.ne']; ring
      linarith
  have hsum_gt : 2 * Real.pi / (k : ℝ) < prevGap θ i + nextGap θ i := by
    by_cases hj0 : 0 < j.1
    · linarith [hprev_eq_of_pos hj0]
    · have hlt : j.1 + 1 < k := by omega
      linarith [hnext_eq_of (Or.inl hlt)]
  exact ⟨hprev_le, hnext_le, hsum_gt, hnext_eq_of, fun h ↦ hprev_eq_of_pos (by omega)⟩

private lemma notMem_subgon_hull_of_ge {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    {θ : Fin n → ℝ} (hmono : StrictMono θ)
    (hIco : ∀ i : Fin n, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hreg : ∀ j : Fin k, θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))
    (hconv_k : (PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
      θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {i : Fin n} (hi : k ≤ i.1) :
    PaperLib.Polygon.ofUnitCircleAngles θ i ∉
      (PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
        θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).hull ℝ := by
  intro hmem
  let j_last : Fin k := ⟨k - 1, by omega⟩
  have hclosed := Set.mem_iInter.mp
    (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv_k.isWeaklyPosConvex hmem) j_last
  rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub, vsub_eq_sub,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply] at hclosed
  have hrot0 : finRotate k j_last = ⟨0, by omega⟩ := by
    apply Fin.ext; exact finRotate_val_of_last j_last (by dsimp [j_last]; omega)
  have hα : θ ⟨k - 1, by omega⟩ < θ i := hmono (by change k - 1 < i.1; omega)
  have hγ : θ i < 2 * Real.pi := (hIco i).2
  have hθ0 : θ ⟨0, by omega⟩ = 0 := by
    have h := hreg ⟨0, by omega⟩
    simpa using h
  have hα_pos : 0 < θ ⟨k - 1, by omega⟩ := by
    have hlt : (⟨0, by omega⟩ : Fin n) < ⟨k - 1, by omega⟩ := by
      change 0 < k - 1; omega
    linarith [hθ0, hmono hlt]
  simp only [hrot0, PiLp.sub_apply, PaperLib.Polygon.ofUnitCircleAngles_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hclosed
  have hclosed' :
      0 ≤ (Real.cos (2 * Real.pi) - Real.cos (θ ⟨k - 1, by omega⟩)) *
            (Real.sin (θ i) - Real.sin (θ ⟨k - 1, by omega⟩)) -
          (Real.sin (2 * Real.pi) - Real.sin (θ ⟨k - 1, by omega⟩)) *
            (Real.cos (θ i) - Real.cos (θ ⟨k - 1, by omega⟩)) := by
    rw [Real.cos_two_pi, Real.sin_two_pi]
    simpa [j_last, hθ0] using hclosed
  have hdet :
      (Real.cos (2 * Real.pi) - Real.cos (θ ⟨k - 1, by omega⟩)) *
          (Real.sin (θ i) - Real.sin (θ ⟨k - 1, by omega⟩)) -
        (Real.sin (2 * Real.pi) - Real.sin (θ ⟨k - 1, by omega⟩)) *
          (Real.cos (θ i) - Real.cos (θ ⟨k - 1, by omega⟩)) =
      -(4 * Real.sin ((θ i - θ ⟨k - 1, by omega⟩) / 2) *
          Real.sin ((2 * Real.pi - θ i) / 2) *
          Real.sin ((2 * Real.pi - θ ⟨k - 1, by omega⟩) / 2)) := by
    have h := trig_det_unit_circle_local (θ ⟨k - 1, by omega⟩) (θ i) (2 * Real.pi)
    linarith
  have s1 : 0 < Real.sin ((θ i - θ ⟨k - 1, by omega⟩) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin ((2 * Real.pi - θ i) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin ((2 * Real.pi - θ ⟨k - 1, by omega⟩) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hneg : 4 * Real.sin ((θ i - θ ⟨k - 1, by omega⟩) / 2) *
      Real.sin ((2 * Real.pi - θ i) / 2) *
      Real.sin ((2 * Real.pi - θ ⟨k - 1, by omega⟩) / 2) > 0 := by positivity
  linarith

/-! ### 4. Interior Diagonal Local Cone-Sector Chart Helper -/

private lemma hasConeSectorAngles_interior_openEdge
    {K₂ : ConvexBody E2} [Nonempty (frontier (K₂ : Set E2))]
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    {k : ℕ} {poly_k : Polygon E2 k}
    (hconv_k : poly_k.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {j : Fin k} {x : (K₂ : Set E2)}
    (hx_int : x.1 ∈ interior (K₂ : Set E2))
    (hx_edge : x.1 ∈ openSegment ℝ (poly_k j) (poly_k (finRotate k j)))
    (hcone : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x)) = 2 * Real.pi) :
    P.HasConeSectorAngles
      (f '' PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂) (poly_k.hull ℝ))
      (f '' (PaperLib.Metric.MetricGlue.liftBodySetLeft (isometry_frontierToBody K₂)
          (closure ((K₂ : Set E2) \ poly_k.hull ℝ)) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr (isometry_frontierToBody K₂)
          (isometry_frontierToBody K₂))))
      (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
        (isometry_frontierToBody K₂) x))
      Real.pi Real.pi := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have : CompleteSpace (frontier (K₂ : Set E2)) := isClosed_frontier.completeSpace_coe
  let hi := isometry_frontierToBody K₂
  -- Non-incident open edge half-planes of `poly_k` form an open neighborhood of `x.1`.
  let S_idx : Finset (Fin k) := Finset.univ.filter fun l ↦ l ≠ j
  let U : Set E2 := ⋂ l ∈ S_idx, poly_k.openEdgeHalfPlane EuclideanGeometry.stdPlaneOrientation l
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun l _ ↦
      Polygon.isOpen_openEdgeHalfPlane EuclideanGeometry.stdPlaneOrientation poly_k l
  have hx_U : x.1 ∈ U := by
    simp only [U, Set.mem_iInter]
    intro l hl
    have hlj : l ≠ j := (Finset.mem_filter.mp hl).2
    rcases hx_edge with ⟨a, b, ha, hb, hab, hcomb⟩
    rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub]
    have hlin : x.1 - poly_k l =
        a • (poly_k j - poly_k l) + b • (poly_k (finRotate k j) - poly_k l) := by
      have h1 : (a + b) • poly_k l = poly_k l := by rw [hab, one_smul]
      rw [add_smul] at h1
      calc x.1 - poly_k l
          = a • poly_k j + b • poly_k (finRotate k j) - (a • poly_k l + b • poly_k l) := by
              rw [hcomb, h1]
        _ = a • (poly_k j - poly_k l) + b • (poly_k (finRotate k j) - poly_k l) := by
              rw [smul_sub, smul_sub]; abel
    rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h0_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly_k.edgeVec l)
        (poly_k j - poly_k l) := by
      have hm := Set.mem_iInter.mp
        (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv_k.isWeaklyPosConvex
          (Polygon.apply_mem_hull ℝ poly_k j)) l
      rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hm
    have h1_nn : 0 ≤ EuclideanGeometry.stdPlaneOrientation.areaForm (poly_k.edgeVec l)
        (poly_k (finRotate k j) - poly_k l) := by
      have hm := Set.mem_iInter.mp
        (Polygon.hull_subset_iInter_closedEdgeHalfPlane hconv_k.isWeaklyPosConvex
          (Polygon.apply_mem_hull ℝ poly_k (finRotate k j))) l
      rwa [Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub] at hm
    by_cases hjl : j = finRotate k l
    · have hne1 : finRotate k j ≠ l := by
        have hk3 : 3 ≤ k := hconv_k.three_le
        intro heq
        have hval := congrArg Fin.val heq
        have hjval := congrArg Fin.val hjl
        have h1 := Fin.coe_finRotate_eq_ite j
        have h2 := Fin.coe_finRotate_eq_ite l
        split_ifs at h1 h2 <;> omega
      have hne2 : finRotate k j ≠ finRotate k l := fun heq ↦ hlj ((finRotate k).injective heq).symm
      have hpos := (Polygon.isStrictlyPosConvex_iff.mp hconv_k).2 l (finRotate k j) hne1 hne2
      rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hpos
      nlinarith [mul_nonneg ha.le h0_nn, mul_pos hb hpos]
    · have hpos := (Polygon.isStrictlyPosConvex_iff.mp hconv_k).2 l j hlj.symm hjl
      rw [Polygon.mem_openEdgeHalfPlane_iff, vsub_eq_sub] at hpos
      nlinarith [mul_pos ha hpos, mul_nonneg hb.le h1_nn]
  obtain ⟨R₁, hR₁_pos, hball_U⟩ := Metric.isOpen_iff.mp hU_open x.1 hx_U
  obtain ⟨R₂, hR₂_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior x.1 hx_int
  -- Express the `j`-th edge closed half-plane as `Hpos = {y | 0 ≤ ⟪y - x.1, v⟫}`.
  let v : E2 := EuclideanGeometry.rot90 (poly_k.edgeVec j)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : ‖poly_k.edgeVec j‖ = 0 := by
      rw [← EuclideanGeometry.norm_rot90]
      change ‖v‖ = 0
      rw [hv0, norm_zero]
    have h0 := norm_eq_zero.mp hnorm
    rw [Polygon.edgeVec_def, vsub_eq_sub, sub_eq_zero] at h0
    exact hconv_k.isWeaklyPosConvex.hasNondegenerateEdges j h0.symm
  let Hpos : Set E2 := {y : E2 | 0 ≤ ⟪y - x.1, v⟫}
  have hHpos_eq : Hpos = poly_k.closedEdgeHalfPlane EuclideanGeometry.stdPlaneOrientation j := by
    ext y
    simp only [Hpos, Set.mem_ofPred_eq, Polygon.mem_closedEdgeHalfPlane_iff, vsub_eq_sub,
      areaForm_eq_inner_perpVec2]
    have hx_zero : ⟪x.1 - poly_k j, v⟫ = 0 := by
      rcases hx_edge with ⟨a, b, _, _, hab, hcomb⟩
      have hsub : x.1 - poly_k j = b • poly_k.edgeVec j := by
        rw [← hcomb, Polygon.edgeVec_def, vsub_eq_sub]
        have ha1 : a = 1 - b := by linarith
        rw [ha1, sub_smul, one_smul, smul_sub]; abel
      rw [hsub, inner_smul_left, RCLike.conj_to_real, EuclideanGeometry.inner_self_rot90, mul_zero]
    have hdiff : ⟪y - poly_k j, v⟫ = ⟪y - x.1, v⟫ := by
      have : y - poly_k j = (y - x.1) + (x.1 - poly_k j) := by abel
      rw [this, inner_add_left, hx_zero, add_zero]
    rw [hdiff]
  have hlocal_eq : ∀ y ∈ Metric.ball x.1 R₁, y ∈ poly_k.hull ℝ ↔ y ∈ Hpos := by
    intro y hy
    rw [hHpos_eq, hconv_k.hull_eq_iInter_closedEdgeHalfPlane, Set.mem_iInter]
    refine ⟨fun h ↦ h j, fun hj l ↦ ?_⟩
    by_cases hlj : l = j
    · exact hlj ▸ hj
    · exact Polygon.openEdgeHalfPlane_subset_closedEdgeHalfPlane _ _ _
        (Set.mem_iInter₂.mp (hball_U hy) l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hlj⟩))
  -- Take the interior flat cone chart and restrict to a smaller radius inside `ball x.1 (min R₁
  -- R₂)`.
  obtain ⟨r₀, hr₀, φ₀, hφ₀_iso, hφ₀_vert, hφ₀_rng, hφ₀_half⟩ :=
    exists_interior_coneChart_left K₂ x hx_int
  obtain ⟨u₀, _, _, hpre_pos₀, hpre_neg₀⟩ := hφ₀_half hv_ne
  set r : ℝ := min r₀ (min (R₁ / 2) (R₂ / 3))
  have hr_pos : 0 < r := lt_min hr₀ (lt_min (half_pos hR₁_pos) (by positivity))
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_lt_R₁ : r < R₁ := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
    (half_lt_self hR₁_pos)
  have h2r_lt_R₂ : 2 * r < R₂ := by
    have : r ≤ R₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let φ : Metric.closedBall (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r →
      PlanarBodyDouble K₂ :=
    fun z ↦ φ₀ ⟨z.1, Metric.closedBall_subset_closedBall hr_le_r₀ z.2⟩
  have hφ_iso : Isometry φ :=
    hφ₀_iso.comp (Isometry.of_dist_eq fun _ _ ↦ rfl)
  have hφ_vert : φ ⟨.vertex, Metric.mem_closedBall_self hr_pos.le⟩ =
      PaperLib.Metric.MetricGlue.inl hi hi x := hφ₀_vert
  have hφ_rng : Set.range φ = Metric.closedBall (PaperLib.Metric.MetricGlue.inl hi hi x) r := by
    ext q
    constructor
    · rintro ⟨z, rfl⟩
      rw [Metric.mem_closedBall, ← hφ_vert, hφ_iso.dist_eq]
      exact Metric.mem_closedBall.mp z.2
    · intro hq
      have hq₀ : q ∈ Set.range φ₀ := by
        rw [hφ₀_rng]; exact Metric.closedBall_subset_closedBall hr_le_r₀ hq
      rcases hq₀ with ⟨z, rfl⟩
      have hz_r : z.1 ∈ Metric.closedBall
          (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r := by
        rw [Metric.mem_closedBall] at hq ⊢
        rw [← hφ₀_vert, hφ₀_iso.dist_eq] at hq
        exact hq
      exact ⟨⟨z.1, hz_r⟩, rfl⟩
  -- Every point `φ z` lies on the left sheet strictly inside `ball x.1 R₁` and off `range inr`.
  have hφ_inl : ∀ z : Metric.closedBall
      (.vertex : Metric.MetricCone (AddCircle (2 * Real.pi))) r,
      ∃ w : (K₂ : Set E2), w.1 ∈ Metric.ball x.1 R₁ ∧
        φ z = PaperLib.Metric.MetricGlue.inl hi hi w ∧
        φ z ∉ Set.range (PaperLib.Metric.MetricGlue.inr hi hi) := by
    intro z
    have hdist : dist (φ z) (PaperLib.Metric.MetricGlue.inl hi hi x) ≤ r := by
      rw [← hφ_vert, hφ_iso.dist_eq]; exact Metric.mem_closedBall.mp z.2
    have hnot_inr : ∀ y : (K₂ : Set E2), φ z ≠ PaperLib.Metric.MetricGlue.inr hi hi y := by
      intro y heq
      rw [heq, PaperLib.Metric.MetricGlue.dist_inr_inl] at hdist
      have h2r_le : 2 * r ≤
        PaperLib.Metric.MetricGlue.seamDist (frontierToBody K₂) (frontierToBody K₂) x y := by
        refine PaperLib.Metric.MetricGlue.le_seamDist fun a ↦ ?_
        have ha_not : a.1 ∉ Metric.ball x.1 R₂ := fun hm ↦ a.2.2 (hball_int hm)
        rw [Metric.mem_ball, not_lt] at ha_not
        have hd1 : R₂ ≤ dist x (frontierToBody K₂ a) := by
          simpa [Subtype.dist_eq, coe_frontierToBody, dist_comm] using ha_not
        linarith [dist_nonneg (x := frontierToBody K₂ a) (y := y)]
      linarith
    have hmem_l : ∃ w : (K₂ : Set E2), φ z = PaperLib.Metric.MetricGlue.inl hi hi w := by
      induction hq : φ z using PaperLib.Metric.MetricGlue.ind with
      | hl w => exact ⟨w, rfl⟩
      | hr y => exact absurd hq (hnot_inr y)
    rcases hmem_l with ⟨w, hw⟩
    have hw_ball : w.1 ∈ Metric.ball x.1 R₁ := by
      rw [hw, PaperLib.Metric.MetricGlue.dist_inl_inl, Subtype.dist_eq] at hdist
      rw [Metric.mem_ball]; exact lt_of_le_of_lt hdist hr_lt_R₁
    exact ⟨w, hw_ball, hw, fun ⟨y, hy⟩ ↦ hnot_inr y hy.symm⟩
  have hcl_local : ∀ y ∈ Metric.ball x.1 R₁,
      y ∈ closure ((K₂ : Set E2) \ poly_k.hull ℝ) ↔ y ∈ closure ((K₂ : Set E2) \ Hpos) := by
    intro y hy
    simp only [mem_closure_iff_nhds]
    constructor
    · intro h U hU
      obtain ⟨w, ⟨hwU, hwB⟩, hwK, hwnot⟩ :=
        h (U ∩ Metric.ball x.1 R₁) (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hy))
      exact ⟨w, hwU, hwK, fun hwH ↦ hwnot ((hlocal_eq w hwB).mpr hwH)⟩
    · intro h U hU
      obtain ⟨w, ⟨hwU, hwB⟩, hwK, hwnot⟩ :=
        h (U ∩ Metric.ball x.1 R₁) (Filter.inter_mem hU (Metric.isOpen_ball.mem_nhds hy))
      exact ⟨w, hwU, hwK, fun hwH ↦ hwnot ((hlocal_eq w hwB).mp hwH)⟩
  refine hasConeSectorAngles_map_isometryEquiv (u₀ := u₀) K₂ f hcone.symm Real.pi_pos Real.pi_pos
    (by ring) hr_pos ?_
  refine ⟨φ, hφ_iso, hφ_vert, hφ_rng, ?_, ?_⟩
  · ext z
    obtain ⟨w, hw_ball, hw_eq, _⟩ := hφ_inl z
    have h0 : φ z ∈ PaperLib.Metric.MetricGlue.liftBodySetLeft hi Hpos ↔
        z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi) := by
      have hz0 := Set.ext_iff.mp hpre_pos₀ ⟨z.1, Metric.closedBall_subset_closedBall hr_le_r₀ z.2⟩
      exact hz0
    change φ z ∈ PaperLib.Metric.MetricGlue.liftBodySetLeft hi (poly_k.hull ℝ) ↔
      z.1 ∈ coneSector (2 * Real.pi) u₀ (u₀ + Real.pi)
    rw [← h0, hw_eq, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff,
      PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
    constructor
    · rintro ⟨w', hw', hinj⟩
      have heq := (PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective hinj
      exact ⟨w, (hlocal_eq w.1 hw_ball).mp (heq ▸ hw'), rfl⟩
    · rintro ⟨w', hw', hinj⟩
      have heq := (PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective hinj
      exact ⟨w, (hlocal_eq w.1 hw_ball).mpr (heq ▸ hw'), rfl⟩
  · ext z
    obtain ⟨w, hw_ball, hw_eq, hnot_inr⟩ := hφ_inl z
    have h0 : φ z ∈ PaperLib.Metric.MetricGlue.liftBodySetLeft hi (closure ((K₂ : Set E2) \ Hpos)) ∪
          Set.range (PaperLib.Metric.MetricGlue.inr hi hi) ↔
        z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi) := by
      have hz0 := Set.ext_iff.mp hpre_neg₀ ⟨z.1, Metric.closedBall_subset_closedBall hr_le_r₀ z.2⟩
      exact hz0
    change φ z ∈
        PaperLib.Metric.MetricGlue.liftBodySetLeft hi (closure ((K₂ : Set E2) \ poly_k.hull ℝ)) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr hi hi) ↔
      z.1 ∈ coneSector (2 * Real.pi) (u₀ + Real.pi) (u₀ + 2 * Real.pi)
    rw [← h0, Set.mem_union, Set.mem_union, or_iff_left hnot_inr, or_iff_left hnot_inr, hw_eq,
      PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff,
        PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
    constructor
    · rintro ⟨w', hw', hinj⟩
      have heq := (PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective hinj
      exact ⟨w, (hcl_local w.1 hw_ball).mp (heq ▸ hw'), rfl⟩
    · rintro ⟨w', hw', hinj⟩
      have heq := (PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective hinj
      exact ⟨w, (hcl_local w.1 hw_ball).mpr (heq ▸ hw'), rfl⟩

/-! ### 5. Boundary Vertex and Shared-Edge Local Cone-Sector Chart Helpers -/

private lemma hasConeSectorAngles_subgon_vertex
    {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ)
    (hIco : ∀ i : Fin n, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hreg : ∀ j : Fin k, θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))
    {K₂ : ConvexBody E2} [Nonempty (frontier (K₂ : Set E2))]
    (hconv : (PaperLib.Polygon.ofUnitCircleAngles θ).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    (hhull : (PaperLib.Polygon.ofUnitCircleAngles θ).hull ℝ = (K₂ : Set E2))
    (hconv_k : (PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
      θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    (j : Fin k) (x : (K₂ : Set E2))
    (hxj : x.1 = (PaperLib.Polygon.ofUnitCircleAngles fun l : Fin k ↦
      θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩) j) :
    let poly_k := PaperLib.Polygon.ofUnitCircleAngles fun l : Fin k ↦
      θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩
    let hi := isometry_frontierToBody K₂
    let αk : ℝ := Real.pi - 2 * Real.pi / (k : ℝ)
    P.HasConeSectorAngles
      (f '' PaperLib.Metric.MetricGlue.liftBodySetLeft hi (poly_k.hull ℝ))
      (f '' (PaperLib.Metric.MetricGlue.liftBodySetLeft hi
          (closure ((K₂ : Set E2) \ poly_k.hull ℝ)) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr hi hi)))
      (f (PaperLib.Metric.MetricGlue.inl hi hi x))
      αk (P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) - αk) := by
  intro poly_k hi αk
  have hn3 : 3 ≤ n := le_trans hk hkn
  have hk_pos : (0 : ℝ) < k := by positivity
  let θk : Fin k → ℝ := fun l ↦ θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩
  let poly_n : Polygon E2 n := PaperLib.Polygon.ofUnitCircleAngles θ
  let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  have hmono_k : StrictMono θk := fun a b hab ↦ hmono (show (⟨a.1, _⟩ : Fin n) < ⟨b.1, _⟩ from hab)
  have hIco_k : ∀ l : Fin k, 0 ≤ θk l ∧ θk l < 2 * Real.pi := fun l ↦ hIco ⟨l.1, _⟩
  have hpoly_k_eq : poly_k j = poly_n i := by
    simp only [poly_k, poly_n, i, PaperLib.Polygon.ofUnitCircleAngles_apply]
  have hαk_pos : 0 < αk := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv : 2 * Real.pi / (k : ℝ) ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk3
    dsimp [αk]; linarith [Real.pi_pos]
  have hangle_k : (poly_k.map EuclideanGeometry.planeToComplexL2).interiorAngle j = αk := by
    rw [interiorAngle_ofUnitCircleAngles hk hmono_k hIco_k j]
    have hgap := reg_gap_eq hk hreg j
    rw [hgap.1, hgap.2]; dsimp [αk]; ring
  have hx_fr : x.1 ∈ frontier (K₂ : Set E2) := by
    have h := hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inl ⟨i, rfl⟩)
    rw [hhull] at h
    rwa [hxj, hpoly_k_eq]
  set θj : ℝ := (poly_n.map EuclideanGeometry.planeToComplexL2).interiorAngle i
  have hθj_Ioo : 0 < θj ∧ θj < Real.pi := hconv.interiorAngle_mem_Ioo_pi i
  have hθj_eq : θj = Real.pi - (prevGap θ i + nextGap θ i) / 2 :=
    interiorAngle_ofUnitCircleAngles hn3 hmono hIco i
  have hcone_eq : 2 * θj = P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) := by
    have hsub : x = ⟨poly_n i, hhull ▸ Polygon.apply_mem_hull ℝ poly_n i⟩ :=
      Subtype.ext (hxj.trans hpoly_k_eq)
    rw [hsub]
    exact (coneAngle_of_isometryEquiv_vertex K₂ hconv hhull f i).symm
  have hgaps := ambient_gaps_at_subgon_vertex hk hkn hmono hIco hreg j
  have hβ_pos : 0 < P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) - αk := by
    rw [← hcone_eq, hθj_eq]; dsimp [αk]; linarith [hgaps.1, hgaps.2.1, hαk_pos]
  obtain ⟨Rn, hRn_pos, hWn⟩ := hconv.exists_vertex_local_wedge i
  obtain ⟨Rk, hRk_pos, hWk⟩ := hconv_k.exists_vertex_local_wedge j
  set R : ℝ := min Rn Rk
  have hR_pos : 0 < R := lt_min hRn_pos hRk_pos
  have hWn_R := wedge_shrink_radius (min_le_left Rn Rk) hWn
  have hWk_R := wedge_shrink_radius (min_le_right Rn Rk) hWk
  set ψn : ℝ :=
    (EuclideanGeometry.planeToComplexL2 (poly_n (finRotate n i) - poly_n i)).arg
  set ψk : ℝ :=
    (EuclideanGeometry.planeToComplexL2 (poly_k (finRotate k j) - poly_k j)).arg
  have hWn' : (K₂ : Set E2) ∩ Metric.closedBall x.1 R =
      {y ∈ Metric.closedBall x.1 R |
        y = x.1 ∨ ∃ (ρ φ : ℝ), 0 < ρ ∧ φ ∈ Set.Icc 0 θj ∧
          y = x.1 + ρ • WithLp.toLp 2 ![Real.cos (ψn + φ), Real.sin (ψn + φ)]} := by
    rw [hhull] at hWn_R
    rw [hxj, hpoly_k_eq]
    exact hWn_R
  set a : ℝ := (2 * Real.pi / (k : ℝ) - nextGap θ i) / 2
  have ha_nn : 0 ≤ a := by dsimp [a]; linarith [hgaps.2.1]
  have hab : a < a + αk := by linarith [hαk_pos]
  have hb_le : a + αk ≤ θj := by rw [hθj_eq]; dsimp [a, αk]; linarith [hgaps.1]
  have hdir_shift : ∀ φ : ℝ,
      WithLp.toLp 2 ![Real.cos (ψk + φ), Real.sin (ψk + φ)] =
        WithLp.toLp 2 ![Real.cos (ψn + (a + φ)), Real.sin (ψn + (a + φ))] := by
    intro φ
    have hgn := nextGap_pos_and_lt hn3 hmono hIco i
    have hgk := nextGap_pos_and_lt hk hmono_k hIco_k j
    have hr_n : 0 < 2 * Real.sin (nextGap θ i / 2) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hgn.1]) (by linarith [hgn.2]))
    have hr_k : 0 < 2 * Real.sin (nextGap θk j / 2) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith [hgk.1]) (by linarith [hgk.2]))
    have hψk_eq : WithLp.toLp 2 ![Real.cos (ψk + φ), Real.sin (ψk + φ)] =
        WithLp.toLp 2 ![Real.cos (θk j + nextGap θk j / 2 + Real.pi / 2 + φ),
          Real.sin (θk j + nextGap θk j / 2 + Real.pi / 2 + φ)] := by
      dsimp [ψk]
      rw [outVec_ofUnitCircleAngles θk j]
      exact unitDir_arg_add hr_k
    have hψn_eq : WithLp.toLp 2 ![Real.cos (ψn + (a + φ)), Real.sin (ψn + (a + φ))] =
        WithLp.toLp 2 ![Real.cos (θ i + nextGap θ i / 2 + Real.pi / 2 + (a + φ)),
          Real.sin (θ i + nextGap θ i / 2 + Real.pi / 2 + (a + φ))] := by
      dsimp [ψn]
      rw [outVec_ofUnitCircleAngles θ i]
      exact unitDir_arg_add hr_n
    rw [hψk_eq, hψn_eq]
    have hgk_eq : nextGap θk j = 2 * Real.pi / (k : ℝ) := (reg_gap_eq hk hreg j).1
    have hangle_eq : θk j + nextGap θk j / 2 + Real.pi / 2 + φ =
        θ i + nextGap θ i / 2 + Real.pi / 2 + (a + φ) := by
      rw [hgk_eq]; dsimp [θk, i, a]; ring
    rw [hangle_eq]
  have hWk' : poly_k.hull ℝ ∩ Metric.closedBall x.1 R =
      {y ∈ Metric.closedBall x.1 R |
        y = x.1 ∨ ∃ (ρ t : ℝ), 0 < ρ ∧ t ∈ Set.Icc a (a + αk) ∧
          y = x.1 + ρ • WithLp.toLp 2 ![Real.cos (ψn + t), Real.sin (ψn + t)]} := by
    rw [hxj, hWk_R, hangle_k]
    ext y
    simp only [Set.mem_sep_iff]
    refine and_congr_right fun _ ↦ or_congr_right ?_
    constructor
    · rintro ⟨ρ, φ, hρ, hφ, rfl⟩
      exact ⟨ρ, a + φ, hρ, ⟨by linarith [hφ.1], by linarith [hφ.2]⟩, by rw [hdir_shift φ]⟩
    · rintro ⟨ρ, t, hρ, ht, rfl⟩
      refine ⟨ρ, t - a, hρ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
      rw [hdir_shift (t - a), add_sub_cancel]
  obtain ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, hpre_pos, hpre_neg⟩ :=
    hasConeSectorAngles_frontSubsector_at_boundary K₂ x hx_fr hθj_Ioo.1
      hθj_Ioo.2.le hR_pos ha_nn hab hb_le hWn' hWk'
  exact hasConeSectorAngles_map_isometryEquiv (u₀ := a) K₂ f hcone_eq hαk_pos hβ_pos
    (by rw [← hcone_eq]; ring) hr ⟨φ, hφ_iso, hφ_vert, hφ_rng, hpre_pos, hpre_neg⟩

private lemma hasConeSectorAngles_subgon_sharedEdge
    {n k : ℕ} (hkn : k ≤ n) {θ : Fin n → ℝ}
    {K₂ : ConvexBody E2} [Nonempty (frontier (K₂ : Set E2))]
    (hconv : (PaperLib.Polygon.ofUnitCircleAngles θ).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    (hhull : (PaperLib.Polygon.ofUnitCircleAngles θ).hull ℝ = (K₂ : Set E2))
    (hconv_k : (PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
      θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation)
    {P : ConvexPolyhedralSphere.{u}} (f : PlanarBodyDouble K₂ ≃ᵢ P)
    {j : Fin k} (hshared : j.1 + 1 < k ∨ k = n) {x : (K₂ : Set E2)}
    (hx_edge : x.1 ∈ openSegment ℝ
      ((PaperLib.Polygon.ofUnitCircleAngles fun l : Fin k ↦ θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩) j)
      ((PaperLib.Polygon.ofUnitCircleAngles fun l : Fin k ↦
        θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩) (finRotate k j)))
    (hcone_2pi : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody K₂)
      (isometry_frontierToBody K₂) x)) = 2 * Real.pi) :
    let poly_k := PaperLib.Polygon.ofUnitCircleAngles fun l : Fin k ↦
      θ ⟨l.1, lt_of_lt_of_le l.2 hkn⟩
    let hi := isometry_frontierToBody K₂
    P.HasConeSectorAngles
      (f '' PaperLib.Metric.MetricGlue.liftBodySetLeft hi (poly_k.hull ℝ))
      (f '' (PaperLib.Metric.MetricGlue.liftBodySetLeft hi
          (closure ((K₂ : Set E2) \ poly_k.hull ℝ)) ∪
        Set.range (PaperLib.Metric.MetricGlue.inr hi hi)))
      (f (PaperLib.Metric.MetricGlue.inl hi hi x)) Real.pi Real.pi := by
  intro poly_k hi
  let poly_n : Polygon E2 n := PaperLib.Polygon.ofUnitCircleAngles θ
  let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  have hpoly_k_eq : ∀ l : Fin k, poly_k l = poly_n ⟨l.1, lt_of_lt_of_le l.2 hkn⟩ := fun l ↦ by
    simp only [poly_k, poly_n, PaperLib.Polygon.ofUnitCircleAngles_apply]
  have hrot_eq : poly_k (finRotate k j) = poly_n (finRotate n i) := by
    rw [hpoly_k_eq (finRotate k j)]
    congr 1
    apply Fin.ext
    rcases hshared with hlt | rfl
    · rw [finRotate_val_of_lt j hlt, finRotate_val_of_lt i (by dsimp [i]; omega)]
    · rfl
  have hx_edge_n : x.1 ∈ openSegment ℝ (poly_n i) (poly_n (finRotate n i)) := by
    rwa [← hpoly_k_eq j, ← hrot_eq]
  have hx_fr : x.1 ∈ frontier (K₂ : Set E2) := by
    have h := hconv.mem_frontier_hull_iff_vertex_or_openEdge.mpr (Or.inr ⟨i, hx_edge_n⟩)
    rwa [hhull] at h
  obtain ⟨Rn, hRn_pos, hWn⟩ := hconv.exists_openEdge_local_halfDisk i hx_edge_n
  obtain ⟨Rk, hRk_pos, hWk⟩ := hconv_k.exists_openEdge_local_halfDisk j hx_edge
  set R : ℝ := min Rn Rk
  have hR_pos : 0 < R := lt_min hRn_pos hRk_pos
  have hWn' := wedge_shrink_radius (min_le_left Rn Rk) hWn
  have hWk' := wedge_shrink_radius (min_le_right Rn Rk) hWk
  rw [hhull] at hWn'
  have hWk'' : poly_k.hull ℝ ∩ Metric.closedBall x.1 R =
      {y ∈ Metric.closedBall x.1 R |
        y = x.1 ∨ ∃ (ρ t : ℝ), 0 < ρ ∧ t ∈ Set.Icc 0 Real.pi ∧
          y = x.1 + ρ • WithLp.toLp 2
            ![Real.cos ((EuclideanGeometry.planeToComplexL2
                (poly_n (finRotate n i) - poly_n i)).arg + t),
              Real.sin ((EuclideanGeometry.planeToComplexL2
                (poly_n (finRotate n i) - poly_n i)).arg + t)]} := by
    rw [hpoly_k_eq j, hrot_eq] at hWk'
    exact hWk'
  obtain ⟨r, hr, φ, hφ_iso, hφ_vert, hφ_rng, hpre_pos, hpre_neg⟩ :=
    hasConeSectorAngles_frontSubsector_at_boundary K₂ x hx_fr Real.pi_pos le_rfl hR_pos
      le_rfl Real.pi_pos le_rfl hWn' hWk''
  refine hasConeSectorAngles_map_isometryEquiv (u₀ := 0) K₂ f hcone_2pi.symm Real.pi_pos
    Real.pi_pos (by ring) hr ⟨φ, hφ_iso, hφ_vert, hφ_rng, ?_, ?_⟩
  · simpa only [zero_add] using hpre_pos
  · simpa only [zero_add] using hpre_neg

/-! ### 6. Main Theorem: Inscribed Regular Sub-Polygon Quasigeodesic -/

/-- **Inscribed regular sub-polygon quasigeodesic on a doubly-covered unit-circle polygon**:
for any $3 \le k \le n$ and strictly increasing angle sequence `θ : Fin n → ℝ` in `[0, 2π)` whose
first $k$ entries are the regular $k$-gon angles $2\pi j / k$, on any convex polyhedral sphere `P`
isometric to `PlanarBodyDouble hconv.hullConvexBody` (with vertices matching the extreme points of
`hconv.hullConvexBody`), the lifted front-sheet boundary of the inscribed regular $k$-gon is the
carrier of a `SimpleClosedQuasigeodesic P` passing through precisely $k$ vertices, with both left
and right sector angles strictly less than $\pi$ at every vertex. -/
theorem exists_regularSubgon_quasigeodesic
    {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) {θ : Fin n → ℝ}
    (hmono : StrictMono θ)
    (hIco : ∀ j : Fin n, 0 ≤ θ j ∧ θ j < 2 * Real.pi)
    (hreg : ∀ j : Fin k, θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ))
    (hconv : (PaperLib.Polygon.ofUnitCircleAngles θ).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    [Nonempty (frontier
      ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))]
    {P : ConvexPolyhedralSphere.{u}}
    (f : PlanarBodyDouble hconv.hullConvexBody ≃ᵢ P)
    (hverts : (P.vertices : Set P) =
      {z : P | ∃ x : (hconv.hullConvexBody : Set (EuclideanSpace ℝ (Fin 2))),
        x.1 ∈ ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
        f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody hconv.hullConvexBody)
            (isometry_frontierToBody hconv.hullConvexBody) x) = z}) :
    ∃ Q : SimpleClosedQuasigeodesic P,
      Q.carrier = f '' PaperLib.Metric.MetricGlue.liftBodySetLeft
        (isometry_frontierToBody hconv.hullConvexBody)
        ((PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
          θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).boundary ℝ) ∧
      Q.verticesOn.card = k ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi := by
  classical
  have hn3 : 3 ≤ n := le_trans hk hkn
  have hk_pos : (0 : ℝ) < k := by positivity
  let K₂ : ConvexBody E2 := hconv.hullConvexBody
  let hi := isometry_frontierToBody K₂
  let poly_n : Polygon E2 n := PaperLib.Polygon.ofUnitCircleAngles θ
  let θk : Fin k → ℝ := fun j ↦ θ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  let poly_k : Polygon E2 k := PaperLib.Polygon.ofUnitCircleAngles θk
  have hhull : poly_n.hull ℝ = (K₂ : Set E2) := hconv.coe_hullConvexBody.symm
  have hmono_k : StrictMono θk := fun a b hab ↦ hmono (show (⟨a.1, _⟩ : Fin n) < ⟨b.1, _⟩ from hab)
  have hIco_k : ∀ j : Fin k, 0 ≤ θk j ∧ θk j < 2 * Real.pi := fun j ↦ hIco ⟨j.1, _⟩
  have hconv_k : poly_k.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation :=
    PaperLib.Polygon.isStrictlyPosConvex_ofUnitCircleAngles hk hmono_k
      fun a b ↦ by linarith [(hIco_k a).1, (hIco_k b).2]
  have hpoly_k_eq : ∀ j : Fin k, poly_k j = poly_n ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := fun j ↦ by
    simp only [poly_k, poly_n, θk, PaperLib.Polygon.ofUnitCircleAngles_apply]
  have hverts_in_K₂ : ∀ j : Fin k, poly_k j ∈ (K₂ : Set E2) := fun j ↦ by
    rw [← hhull, hpoly_k_eq j]; exact Polygon.apply_mem_hull ℝ poly_n ⟨j.1, _⟩
  -- 1. Jordan curve and half-surface partition on `PlanarBodyDouble K₂`, transported via `f`.
  let C : Set (PlanarBodyDouble K₂) :=
    PaperLib.Metric.MetricGlue.liftBodySetLeft hi (poly_k.boundary ℝ)
  let Mpos : Set (PlanarBodyDouble K₂) :=
    PaperLib.Metric.MetricGlue.liftBodySetLeft hi (poly_k.hull ℝ)
  let Mneg : Set (PlanarBodyDouble K₂) :=
    PaperLib.Metric.MetricGlue.liftBodySetLeft hi (closure ((K₂ : Set E2) \ poly_k.hull ℝ)) ∪
      Set.range (PaperLib.Metric.MetricGlue.inr hi hi)
  obtain ⟨_, hJordan_C, hMpos_cl, hMneg_cl, hMunion, hMinter⟩ :=
    PaperLib.Metric.MetricGlue.isJordanCurve_and_halfPartition_inscribedPolygon hi
      (coe_frontierToBody K₂) hconv_k hverts_in_K₂
  -- 2. Geodesic polygon tracing `f '' C`.
  let vK : Fin k → (K₂ : Set E2) := fun j ↦ ⟨poly_k j, hverts_in_K₂ j⟩
  let corner : Fin k → P := fun j ↦ f (PaperLib.Metric.MetricGlue.inl hi hi (vK j))
  let edgeArc : Fin k → ℝ → P := fun j t ↦
    f (PaperLib.Metric.MetricGlue.bodyChordArcLeft hi (vK j) (vK (finRotate k j)) t)
  let polyG : GeodesicPolygon P k :=
    { corner := corner
      edgeArc := edgeArc
      edgeLen := fun j ↦ dist (corner j) (corner (finRotate k j))
      isLocalGeodesicArc := fun j ↦ by
        have hseg0 := PaperLib.Metric.MetricGlue.isGeodesicSegment_bodyChordArcLeft hi
          (vK j) (vK (finRotate k j))
        have hseg : TauCeti.IsGeodesicSegment (edgeArc j) (corner j) (corner (finRotate k j)) :=
          { source := by simp [edgeArc, corner]
            target := by simp [edgeArc, corner]
            dist_eq := fun s hs t ht ↦ by
              dsimp [edgeArc, corner]
              rw [f.isometry.dist_eq, f.isometry.dist_eq]
              exact hseg0.dist_eq s hs t ht }
        exact hseg.isLocalGeodesicArc }
  have htrace_eq : polyG.trace = f '' C := by
    rw [GeodesicPolygon.trace_def]
    have hstep : ∀ j : Fin k, polyG.edgeArc j '' Icc 0 1 =
        f '' PaperLib.Metric.MetricGlue.liftBodySetLeft hi
          (segment ℝ (poly_k j) (poly_k (finRotate k j))) :=
      fun j ↦ by
        change (f ∘ PaperLib.Metric.MetricGlue.bodyChordArcLeft hi (vK j)
          (vK (finRotate k j))) '' Icc 0 1 =
          _
        rw [Set.image_comp, PaperLib.Metric.MetricGlue.image_bodyChordArcLeft_Icc]
    simp_rw [hstep, ← Set.image_iUnion]
    congr 1
    ext p
    simp only [C, Set.mem_iUnion, PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff]
    constructor
    · rintro ⟨j, x, hx_seg, rfl⟩
      rw [segment_eq_image_lineMap] at hx_seg
      rcases hx_seg with ⟨t, ht, hline⟩
      exact ⟨x, Polygon.mem_boundary_iff.mpr ⟨j, t, ht, hline⟩, rfl⟩
    · rintro ⟨x, hx_bdry, rfl⟩
      rcases Polygon.mem_boundary_iff.mp hx_bdry with ⟨j, t, ht, hline⟩
      refine ⟨j, x, ?_, rfl⟩
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, hline⟩
  -- 3. Regular `k`-gon interior angle and vertex-angle bounds.
  let αk : ℝ := Real.pi - 2 * Real.pi / (k : ℝ)
  have hαk_pos : 0 < αk := by
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiv : 2 * Real.pi / (k : ℝ) ≤ 2 * Real.pi / 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hk3
    dsimp [αk]; linarith [Real.pi_pos]
  have hαk_lt_pi : αk < Real.pi := by
    dsimp [αk]; linarith [div_pos (mul_pos two_pos Real.pi_pos) hk_pos]
  let leftAngle : P → ℝ := fun q ↦ if ∃ j : Fin k, q = corner j then αk else Real.pi
  let rightAngle : P → ℝ := fun q ↦
    if ∃ j : Fin k, q = corner j then P.coneAngle q - αk else Real.pi
  have hcorner_inj : Function.Injective corner := fun a b hab ↦
    hconv_k.injective (congrArg Subtype.val
      ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective (f.injective hab)))
  have hcone_corner : ∀ j : Fin k,
      P.coneAngle (corner j) =
        2 * (poly_n.map EuclideanGeometry.planeToComplexL2).interiorAngle
          ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ := fun j ↦ by
    have hsub : vK j = ⟨poly_n ⟨j.1, lt_of_lt_of_le j.2 hkn⟩,
        hhull ▸ Polygon.apply_mem_hull ℝ poly_n ⟨j.1, _⟩⟩ := Subtype.ext (hpoly_k_eq j)
    change P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi (vK j))) = _
    rw [hsub]
    exact coneAngle_of_isometryEquiv_vertex K₂ hconv hhull f ⟨j.1, _⟩
  have hbeta_bounds : ∀ j : Fin k, 0 < P.coneAngle (corner j) - αk ∧
      P.coneAngle (corner j) - αk < Real.pi := fun j ↦ by
    let i : Fin n := ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
    rw [hcone_corner j, interiorAngle_ofUnitCircleAngles hn3 hmono hIco i]
    have hgaps := ambient_gaps_at_subgon_vertex hk hkn hmono hIco hreg j
    dsimp [αk]
    exact ⟨by linarith [hgaps.1, hgaps.2.1, hαk_pos], by linarith [hgaps.2.2.1]⟩
  have hopenEdge_not_poly_n : ∀ (j : Fin k) {y : E2},
      y ∈ openSegment ℝ (poly_k j) (poly_k (finRotate k j)) → ∀ i : Fin n, y ≠ poly_n i := by
    intro j y hy i heq
    have hne : poly_k j ≠ poly_k (finRotate k j) :=
      hconv_k.isWeaklyPosConvex.hasNondegenerateEdges j
    have hlt := norm_lt_one_of_mem_openSegment_unit (norm_ofUnitCircleAngles θk j)
      (norm_ofUnitCircleAngles θk (finRotate k j)) hne hy
    rw [heq, norm_ofUnitCircleAngles θ i] at hlt
    exact lt_irrefl 1 hlt
  -- 4. Cone-sector angles at every `q ∈ polyG.trace`.
  have hsector : ∀ q ∈ polyG.trace,
      0 < leftAngle q ∧ 0 < rightAngle q ∧
      leftAngle q ≤ Real.pi ∧ rightAngle q ≤ Real.pi ∧
      leftAngle q + rightAngle q = P.coneAngle q ∧
      P.HasConeSectorAngles (f '' Mpos) (f '' Mneg) q (leftAngle q) (rightAngle q) := by
    intro q hq
    rw [htrace_eq] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rcases (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hp with ⟨x, hx_bdry, rfl⟩
    have hx_fr_k : x.1 ∈ frontier (poly_k.hull ℝ) :=
      hconv_k.frontier_hull_eq_boundary.symm ▸ hx_bdry
    rcases hconv_k.mem_frontier_hull_iff_vertex_or_openEdge.mp hx_fr_k with
      ⟨j, hxj⟩ | ⟨j, hx_edge⟩
    · -- Case 1: Vertex `x.1 = poly_k j`.
      have hq_eq : f (PaperLib.Metric.MetricGlue.inl hi hi x) = corner j := by
        dsimp [corner]; congr 2; exact Subtype.ext hxj
      have hex : ∃ j' : Fin k, f (PaperLib.Metric.MetricGlue.inl hi hi x) = corner j' := ⟨j, hq_eq⟩
      have hL : leftAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) = αk :=
        ite_eq_left_iff.mpr fun h ↦ absurd hex h
      have hR : rightAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) =
          P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) - αk :=
        ite_eq_left_iff.mpr fun h ↦ absurd hex h
      have hβ := hbeta_bounds j
      refine ⟨hL ▸ hαk_pos, hR ▸ hq_eq ▸ hβ.1, hL ▸ hαk_lt_pi.le, hR ▸ hq_eq ▸ hβ.2.le,
        by rw [hL, hR]; ring, ?_⟩
      rw [hL, hR]
      exact hasConeSectorAngles_subgon_vertex hk hkn hmono hIco hreg hconv hhull hconv_k f j x hxj
    · -- Open edge of `poly_k` at edge `j`.
      have hnot_corner : ¬ ∃ j' : Fin k, f (PaperLib.Metric.MetricGlue.inl hi hi x) =
        corner j' := by
        rintro ⟨j', hj'⟩
        have hval : x.1 = poly_k j' := congrArg Subtype.val
          ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective (f.injective hj'))
        exact hopenEdge_not_poly_n j hx_edge ⟨j'.1, lt_of_lt_of_le j'.2 hkn⟩
          (hval.trans (hpoly_k_eq j'))
      have hL : leftAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) = Real.pi :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_corner
      have hR : rightAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) = Real.pi :=
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_corner
      have hcone_2pi : P.coneAngle (f (PaperLib.Metric.MetricGlue.inl hi hi x)) = 2 * Real.pi :=
        coneAngle_of_isometryEquiv_nonvertex K₂ hconv hhull f
          (PaperLib.Metric.MetricGlue.inl hi hi x)
          fun i heq ↦ hopenEdge_not_poly_n j hx_edge i (congrArg Subtype.val
            ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective heq))
      refine ⟨hL ▸ Real.pi_pos, hR ▸ Real.pi_pos, hL ▸ le_rfl, hR ▸ le_rfl,
        by rw [hL, hR, hcone_2pi]; ring, ?_⟩
      rw [hL, hR]
      by_cases hshared : j.1 + 1 < k ∨ k = n
      · -- Case 2: Open edge of `poly_k` is also an open edge of `poly_n`.
        exact hasConeSectorAngles_subgon_sharedEdge hkn hconv hhull hconv_k f
          hshared hx_edge hcone_2pi
      · -- Case 3: Closing diagonal of `poly_k` lies in `interior K₂`.
        push Not at hshared
        have hlast_k : j.1 + 1 = k := by omega
        have hk_lt_n : k < n := lt_of_le_of_ne hkn hshared.2
        let i₀ : Fin n := ⟨k - 1, by omega⟩
        let i₁ : Fin n := ⟨0, by omega⟩
        have hrot0 : finRotate k j = ⟨0, by omega⟩ := by
          apply Fin.ext; exact finRotate_val_of_last j hlast_k
        have hx_diag : x.1 ∈ openSegment ℝ (poly_n i₀) (poly_n i₁) := by
          have hj_eq : poly_k j = poly_n i₀ := by
            rw [hpoly_k_eq j]; congr 1; apply Fin.ext; dsimp [i₀]; omega
          have hrot_eq : poly_k (finRotate k j) = poly_n i₁ := by
            rw [hrot0, hpoly_k_eq ⟨0, by omega⟩]
          rwa [hj_eq, hrot_eq] at hx_edge
        have hne01 : i₀ ≠ i₁ := fun h ↦ by
          have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
        have hna1 : finRotate n i₀ ≠ i₁ := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [finRotate_val_of_lt i₀ (by dsimp [i₀]; omega)] at hv
          dsimp [i₀, i₁] at hv; omega
        have hna2 : finRotate n i₁ ≠ i₀ := fun h ↦ by
          have hv := congrArg Fin.val h
          rw [finRotate_val_of_lt i₁ (by dsimp [i₁]; omega)] at hv
          dsimp [i₀, i₁] at hv; omega
        have hx_int : x.1 ∈ interior (K₂ : Set E2) := by
          have h := openSegment_subset_interior_hull_of_nonadjacent hconv hne01 hna1 hna2 hx_diag
          rwa [hhull] at h
        exact hasConeSectorAngles_interior_openEdge f hconv_k hx_int hx_edge hcone_2pi
  -- 5. Vertex classification for `P.vertices`, `verticesOn`, and `posHalf_gauss_bonnet`.
  have hmem_vertices_iff : ∀ z : P, z ∈ P.vertices ↔
      ∃ i : Fin n, z = f (PaperLib.Metric.MetricGlue.inl hi hi
        ⟨poly_n i, hhull ▸ Polygon.apply_mem_hull ℝ poly_n i⟩) := by
    intro z
    have hz : z ∈ (P.vertices : Set P) ↔ _ := Set.ext_iff.mp hverts z
    rw [Finset.mem_coe] at hz
    rw [hz]
    simp only [Set.mem_ofPred_eq]
    have hext : (K₂ : Set E2).extremePoints ℝ = Set.range poly_n := by
      rw [← hhull, hconv.extremePoints_hull]; rfl
    constructor
    · rintro ⟨x, hx_ext, rfl⟩
      rw [hext] at hx_ext
      rcases hx_ext with ⟨i, hi_eq⟩
      exact ⟨i, by congr 2; exact Subtype.ext hi_eq.symm⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨poly_n i, hhull ▸ Polygon.apply_mem_hull ℝ poly_n i⟩, ?_, rfl⟩
      rw [hext]; exact ⟨i, rfl⟩
  have hvertex_in_posHalf_iff : ∀ z ∈ P.vertices,
      (z ∈ f '' Mpos ↔ ∃ j : Fin k, z = corner j) ∧
      (z ∈ polyG.trace ↔ ∃ j : Fin k, z = corner j) := by
    intro z hz
    rcases (hmem_vertices_iff z).mp hz with ⟨i, rfl⟩
    have hpos_iff : f (PaperLib.Metric.MetricGlue.inl hi hi
        ⟨poly_n i, hhull ▸ Polygon.apply_mem_hull ℝ poly_n i⟩) ∈ f '' Mpos ↔
        ∃ j : Fin k, f (PaperLib.Metric.MetricGlue.inl hi hi
          ⟨poly_n i, hhull ▸ Polygon.apply_mem_hull ℝ poly_n i⟩) = corner j := by
      constructor
      · intro hm
        rcases hm with ⟨p, hp, hfp⟩
        rcases (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mp hp with ⟨w, hw_hull, hpw⟩
        have hval : poly_n i = w.1 :=
          congrArg Subtype.val ((PaperLib.Metric.MetricGlue.isometry_inl hi hi).injective
            ((f.injective hfp).symm.trans hpw.symm))
        have hi_lt : i.1 < k := by
          by_contra hge; push Not at hge
          exact notMem_subgon_hull_of_ge hk hkn hmono hIco hreg hconv_k hge (hval ▸ hw_hull)
        refine ⟨⟨i.1, hi_lt⟩, ?_⟩
        dsimp [corner]; congr 2; exact Subtype.ext (hpoly_k_eq ⟨i.1, hi_lt⟩).symm
      · rintro ⟨j, hj⟩
        rw [hj]
        exact ⟨PaperLib.Metric.MetricGlue.inl hi hi (vK j),
          (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr
            ⟨vK j, Polygon.apply_mem_hull ℝ poly_k j, rfl⟩, rfl⟩
    refine ⟨hpos_iff, ⟨fun ht ↦ hpos_iff.mp ?_, ?_⟩⟩
    · rw [htrace_eq] at ht
      rcases ht with ⟨p, hp, hfp⟩
      have hp' : p ∈ Mpos ∩ Mneg := by
        dsimp only [Mpos, Mneg]
        rw [hMinter]
        exact hp
      exact ⟨p, hp'.1, hfp⟩
    · rintro ⟨j, hj⟩
      rw [hj, htrace_eq]
      exact ⟨PaperLib.Metric.MetricGlue.inl hi hi (vK j),
        (PaperLib.Metric.MetricGlue.mem_liftBodySetLeft_iff hi).mpr
          ⟨vK j, Polygon.mem_boundary_iff.mpr ⟨j, 0, ⟨le_rfl, zero_le_one⟩,
            by simp [Polygon.edgePath, vK]⟩, rfl⟩, rfl⟩
  let Q : SimpleClosedQuasigeodesic P :=
    { numSides := k
      polygon := polyG
      isJordan := htrace_eq ▸ hJordan_C.image f.continuous.continuousOn f.injective.injOn
      posHalf := f '' Mpos
      negHalf := f '' Mneg
      isClosed_posHalf := f.toHomeomorph.isClosed_image.mpr hMpos_cl
      isClosed_negHalf := f.toHomeomorph.isClosed_image.mpr hMneg_cl
      union_eq_univ := by rw [← Set.image_union, hMunion, Set.image_univ, f.surjective.range_eq]
      inter_eq_trace := by rw [← Set.image_inter f.injective, hMinter, htrace_eq]
      leftAngle := leftAngle
      rightAngle := rightAngle
      leftAngle_pos := fun q hq ↦ (hsector q hq).1
      rightAngle_pos := fun q hq ↦ (hsector q hq).2.1
      leftAngle_le_pi := fun q hq ↦ (hsector q hq).2.2.1
      rightAngle_le_pi := fun q hq ↦ (hsector q hq).2.2.2.1
      angle_sum := fun q hq ↦ (hsector q hq).2.2.2.2.1
      hasConeSectorAngles := fun q hq ↦ (hsector q hq).2.2.2.2.2
      posHalf_gauss_bonnet := by
        have hverts_on_eq : P.vertices.filter (· ∈ polyG.trace) =
            Finset.univ.map ⟨corner, hcorner_inj⟩ := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ,
            Function.Embedding.coeFn_mk, true_and]
          constructor
          · rintro ⟨hzV, hzT⟩
            rcases (hvertex_in_posHalf_iff z hzV).2.mp hzT with ⟨j, rfl⟩
            exact ⟨j, rfl⟩
          · rintro ⟨j, rfl⟩
            have hV : corner j ∈ P.vertices :=
              (hmem_vertices_iff (corner j)).mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, by
                dsimp [corner]; congr 2; exact Subtype.ext (hpoly_k_eq j)⟩
            exact ⟨hV, (hvertex_in_posHalf_iff (corner j) hV).2.mpr ⟨j, rfl⟩⟩
        have hterm : ∀ v ∈ P.vertices,
            (if v ∈ polyG.trace then Real.pi - leftAngle v
             else if v ∈ f '' Mpos then P.curvature v else 0) =
            if v ∈ polyG.trace then 2 * Real.pi / (k : ℝ) else 0 := by
          intro v hv
          by_cases hvT : v ∈ polyG.trace
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvT h,
              ite_eq_left_iff.mpr fun h ↦ absurd hvT h]
            have hex := (hvertex_in_posHalf_iff v hv).2.mp hvT
            have hL : leftAngle v = αk := ite_eq_left_iff.mpr fun h ↦ absurd hex h
            rw [hL]; dsimp [αk]; ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvT,
              ite_eq_right_iff.mpr fun h ↦ absurd h hvT]
            have hnotPos : v ∉ f '' Mpos := fun hp ↦
              hvT ((hvertex_in_posHalf_iff v hv).2.mpr ((hvertex_in_posHalf_iff v hv).1.mp hp))
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hnotPos
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hverts_on_eq, Finset.sum_map,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne'] }
  refine ⟨Q, Q.carrier_def.trans htrace_eq, ?_, ?_⟩
  · have hverts_on_eq : Q.verticesOn = Finset.univ.map ⟨corner, hcorner_inj⟩ := by
      ext z
      simp only [SimpleClosedQuasigeodesic.mem_verticesOn_iff,
        SimpleClosedQuasigeodesic.carrier_def,
        Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
      constructor
      · rintro ⟨hzV, hzT⟩
        rcases (hvertex_in_posHalf_iff z hzV).2.mp hzT with ⟨j, rfl⟩
        exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        have hV : corner j ∈ P.vertices :=
          (hmem_vertices_iff (corner j)).mpr ⟨⟨j.1, lt_of_lt_of_le j.2 hkn⟩, by
            dsimp [corner]; congr 2; exact Subtype.ext (hpoly_k_eq j)⟩
        exact ⟨hV, (hvertex_in_posHalf_iff (corner j) hV).2.mpr ⟨j, rfl⟩⟩
    rw [hverts_on_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · intro q hq
    rw [SimpleClosedQuasigeodesic.mem_verticesOn_iff, SimpleClosedQuasigeodesic.carrier_def] at hq
    rcases (hvertex_in_posHalf_iff q hq.1).2.mp hq.2 with ⟨j, rfl⟩
    have hex : ∃ j' : Fin k, corner j = corner j' := ⟨j, rfl⟩
    have hL : Q.leftAngle (corner j) = αk := ite_eq_left_iff.mpr fun h ↦ absurd hex h
    have hR : Q.rightAngle (corner j) = P.coneAngle (corner j) - αk :=
      ite_eq_left_iff.mpr fun h ↦ absurd hex h
    exact ⟨hL ▸ hαk_lt_pi, hR ▸ (hbeta_bounds j).2⟩

/-- Cospherical angle family for $3 \le k \le n$: places the first $k$ vertices at regular $k$-gon
angles $\theta_j = 2\pi j / k$ ($0 \le j < k$) and places the remaining $n - k$ vertices evenly
inside the final open arc $(2\pi(k - 1)/k, 2\pi)$ so that the exterior arc from $\theta_{k - 1}$ to
$\theta_{n - 1}$ and from $\theta_k$ to $2\pi$ each have angular measure strictly less than
$2\pi / k$. -/
noncomputable def cosphericalSubgonAngles (n k : ℕ) (j : Fin n) : ℝ :=
  if j.1 < k then 2 * Real.pi * (j.1 : ℝ) / (k : ℝ)
  else
    2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) +
      (((j.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) * (2 * Real.pi / (k : ℝ))

theorem cosphericalSubgonAngles_of_lt {n k : ℕ} (j : Fin n) (hj : j.1 < k) :
    cosphericalSubgonAngles n k j = 2 * Real.pi * (j.1 : ℝ) / (k : ℝ) := by
  simp [cosphericalSubgonAngles, hj]

theorem strictMono_cosphericalSubgonAngles {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    StrictMono (cosphericalSubgonAngles n k) := by
  have _ := hkn
  have hk_pos : (0 : ℝ) < k := by positivity
  have hstep : 0 < 2 * Real.pi / (k : ℝ) := div_pos (mul_pos two_pos Real.pi_pos) hk_pos
  have hden : (0 : ℝ) < ((n - k : ℕ) : ℝ) + 1 := by positivity
  intro a b hab
  have hab_lt : a.1 < b.1 := hab
  dsimp [cosphericalSubgonAngles]
  split_ifs with ha hb hb2
  · rw [div_lt_div_iff_of_pos_right hk_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hab_lt) (mul_pos two_pos Real.pi_pos)
  · have ha_le : (a.1 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (a.1 : ℝ) + 1 ≤ k := by exact_mod_cast show a.1 + 1 ≤ k by omega
      linarith
    have h1 : 2 * Real.pi * (a.1 : ℝ) / (k : ℝ) ≤ 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) := by
      rw [div_le_div_iff_of_pos_right hk_pos]
      exact mul_le_mul_of_nonneg_left ha_le (mul_pos two_pos Real.pi_pos).le
    have hpos_extra : 0 < (((b.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) *
        (2 * Real.pi / (k : ℝ)) := by positivity
    linarith
  · omega
  · have hsub_lt : a.1 - k < b.1 - k := by omega
    have hfrac : (((a.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) <
        (((b.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) := by
      rw [div_lt_div_iff_of_pos_right hden]
      exact_mod_cast Nat.add_lt_add_right hsub_lt 1
    nlinarith

theorem cosphericalSubgonAngles_mem_Ico_two_pi {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (j : Fin n) :
    0 ≤ cosphericalSubgonAngles n k j ∧ cosphericalSubgonAngles n k j < 2 * Real.pi := by
  have hk_pos : (0 : ℝ) < k := by positivity
  dsimp [cosphericalSubgonAngles]
  split_ifs with hj
  · refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ hk_pos]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) (mul_pos two_pos Real.pi_pos)
  · refine ⟨by
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      positivity, ?_⟩
    have hnum_lt : ((j.1 - k : ℕ) : ℝ) + 1 < ((n - k : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_lt_add_right (show j.1 - k < n - k by omega) 1
    have hfrac_lt_one : (((j.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr hnum_lt
    have hstep : 0 < 2 * Real.pi / (k : ℝ) := div_pos (mul_pos two_pos Real.pi_pos) hk_pos
    have hprod_lt : (((j.1 - k : ℕ) : ℝ) + 1) / (((n - k : ℕ) : ℝ) + 1) *
        (2 * Real.pi / (k : ℝ)) < 2 * Real.pi / (k : ℝ) := by nlinarith
    have hsum_eq : 2 * Real.pi * ((k : ℝ) - 1) / (k : ℝ) + 2 * Real.pi / (k : ℝ) = 2 * Real.pi := by
      field_simp [hk_pos.ne']; ring
    linarith

/-- **Cospherical sub-polygon quasigeodesic**: specialization of
`exists_regularSubgon_quasigeodesic` to the canonical angle sequence
`cosphericalSubgonAngles n k` for $3 \le k \le n$. On any convex polyhedral sphere `P`
isometric to `PlanarBodyDouble hconv.hullConvexBody` (with vertices corresponding to the extreme
points of `hconv.hullConvexBody`), the lifted front-sheet boundary of the inscribed regular $k$-gon
is the carrier of a `SimpleClosedQuasigeodesic P` passing through precisely $k$ vertices, with both
left and right sector angles strictly less than $\pi$ at every vertex. -/
theorem exists_cosphericalSubgon_quasigeodesic
    {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hconv : (PaperLib.Polygon.ofUnitCircleAngles (cosphericalSubgonAngles n k)).IsStrictlyPosConvex
      EuclideanGeometry.stdPlaneOrientation)
    [Nonempty (frontier
      ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))))]
    {P : ConvexPolyhedralSphere.{u}}
    (f : PlanarBodyDouble hconv.hullConvexBody ≃ᵢ P)
    (hverts : (P.vertices : Set P) =
      {z : P | ∃ x : (hconv.hullConvexBody : Set (EuclideanSpace ℝ (Fin 2))),
        x.1 ∈ ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
          Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
        f (PaperLib.Metric.MetricGlue.inl (isometry_frontierToBody hconv.hullConvexBody)
            (isometry_frontierToBody hconv.hullConvexBody) x) = z}) :
    ∃ Q : SimpleClosedQuasigeodesic P,
      Q.carrier = f '' PaperLib.Metric.MetricGlue.liftBodySetLeft
        (isometry_frontierToBody hconv.hullConvexBody)
        ((PaperLib.Polygon.ofUnitCircleAngles fun j : Fin k ↦
          cosphericalSubgonAngles n k ⟨j.1, lt_of_lt_of_le j.2 hkn⟩).boundary ℝ) ∧
      Q.verticesOn.card = k ∧
      ∀ q ∈ Q.verticesOn, Q.leftAngle q < Real.pi ∧ Q.rightAngle q < Real.pi :=
  exists_regularSubgon_quasigeodesic hk hkn
    (strictMono_cosphericalSubgonAngles hk hkn)
    (cosphericalSubgonAngles_mem_Ico_two_pi hk hkn)
    (fun j ↦ cosphericalSubgonAngles_of_lt ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ j.2)
    hconv f hverts

end PolyhedralSurface.PlanarBodyDouble
