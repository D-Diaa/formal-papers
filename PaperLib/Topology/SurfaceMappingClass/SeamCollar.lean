module

public import PaperLib.Topology.SurfaceMappingClass.EquivariantIsotopy
public import PaperLib.Topology.SurfaceMappingClass.HyperbolicCollar
public import PaperLib.Topology.SurfaceMappingClass.KleinDisk
public import PaperLib.Topology.SurfaceMappingClass.KleinBigon
public import PaperLib.Topology.SurfaceMappingClass.PlanarPolygonal

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Segment
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Collar-Conjugation Reduction, Seam Parametrization, and Vertex-Transverse Polygons

This module establishes the foundational collar-shift isotopy and planar polygonalization
primitives used by `SeamApproximation`, `SeamStraightening`, and `PantsBaer`:

1. **Radial Fermi collar shift & collar-conjugation reduction**:
   - `TauCeti.UpperHalfPlane.fermiRadialShiftIsotopy`: explicit `C^0` radial Fermi ambient isotopy
     along a hyperbolic geodesic `l`, shifting `[0, w₀]` onto `[-w₀, w₀]` while fixing
     `r ≤ -2 * w₀` and `r ≥ w₀` pointwise and commuting with every dilation along `l`.
   - `TauCeti.UpperHalfPlane.exists_equivariant_isotopy_rel_of_collarExtension`: reduces
     equivariant ambient isotopy on `P` rel `(interior P)ᶜ` to equivariant ambient isotopy on a
     collar extension `P_ext` rel `(interior P_ext)ᶜ`.
2. **Seam parametrization and transverse seam-map invariant**:
   - `TauCeti.UpperHalfPlane.seamParam`, `TauCeti.UpperHalfPlane.seamArc`, and
     `TauCeti.UpperHalfPlane.IsTransverseSeamMap`.
3. **Vertex-avoiding transverse polygonal paths**:
   - `TauCeti.UpperHalfPlane.exists_simple_polygonalPath_transverse_vertices`: refines
     `TauCeti.exists_simple_polygonalPath_transverse` so that no vertex of the polygonal path lies
     on any forbidden segment `s ∈ L`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation rotation)

/-! ### 1. Radial Fermi Collar Shift and Collar-Conjugation Reduction -/

section CollarConjugation

/-- Piecewise-linear radial shift on `ℝ`: for `w₀ > 0` and `s ∈ [0, 1]`, fixes `r ≤ -2 * w₀` and
`r ≥ w₀`, shifts `0 ↦ -s * w₀`, and stretches `[0, w₀]` linearly onto `[-s * w₀, w₀]`. -/
def radialShiftFun (w₀ s r : ℝ) : ℝ :=
  r - s * w₀ * max 0 (min (1 + r / (2 * w₀)) (1 - r / w₀))

/-- Unfolding lemma for `radialShiftFun`. -/
theorem radialShiftFun_def (w₀ s r : ℝ) :
    radialShiftFun w₀ s r = r - s * w₀ * max 0 (min (1 + r / (2 * w₀)) (1 - r / w₀)) := by rfl

/-- Explicit inverse of `radialShiftFun w₀ s`. -/
def radialShiftInvFun (w₀ s y : ℝ) : ℝ :=
  max y (min ((y + s * w₀) / (1 - s / 2)) ((y + s * w₀) / (1 + s)))

/-- Unfolding lemma for `radialShiftInvFun`. -/
theorem radialShiftInvFun_def (w₀ s y : ℝ) :
    radialShiftInvFun w₀ s y =
      max y (min ((y + s * w₀) / (1 - s / 2)) ((y + s * w₀) / (1 + s))) := by rfl

/-- At `s = 0`, `radialShiftFun` is the identity. -/
@[simp]
theorem radialShiftFun_zero (w₀ r : ℝ) : radialShiftFun w₀ 0 r = r := by
  simp [radialShiftFun]

/-- For `r ≤ -2 * w₀`, `radialShiftFun` is the identity. -/
theorem radialShiftFun_of_le {w₀ : ℝ} (hw₀ : 0 < w₀) (s : ℝ) {r : ℝ} (hr : r ≤ -2 * w₀) :
    radialShiftFun w₀ s r = r := by
  have h1 : 1 + r / (2 * w₀) ≤ 0 := by
    have : r / (2 * w₀) ≤ -1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hmin : min (1 + r / (2 * w₀)) (1 - r / w₀) ≤ 0 := le_trans (min_le_left _ _) h1
  simp [radialShiftFun, max_eq_left hmin]

/-- For `w₀ ≤ r`, `radialShiftFun` is the identity. -/
theorem radialShiftFun_of_ge {w₀ : ℝ} (hw₀ : 0 < w₀) (s : ℝ) {r : ℝ} (hr : w₀ ≤ r) :
    radialShiftFun w₀ s r = r := by
  have h1 : 1 - r / w₀ ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hw₀]; linarith
  have hmin : min (1 + r / (2 * w₀)) (1 - r / w₀) ≤ 0 := le_trans (min_le_right _ _) h1
  simp [radialShiftFun, max_eq_left hmin]

/-- Explicit linear formula for `radialShiftFun` on `[-2 * w₀, 0]`. -/
theorem radialShiftFun_of_mem_neg {w₀ : ℝ} (hw₀ : 0 < w₀) (s : ℝ) {r : ℝ}
    (h1 : -2 * w₀ ≤ r) (h2 : r ≤ 0) :
    radialShiftFun w₀ s r = (1 - s / 2) * r - s * w₀ := by
  have ha : 0 ≤ 1 + r / (2 * w₀) := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * w₀)).mpr (by linarith : (-1) * (2 * w₀) ≤ r)
    linarith
  have hb : 1 + r / (2 * w₀) ≤ 1 - r / w₀ := by
    have : r / (2 * w₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 (by positivity)
    have : 0 ≤ -(r / w₀) := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h2 hw₀.le)
    linarith
  rw [radialShiftFun, min_eq_left hb, max_eq_right ha]
  field_simp [hw₀.ne']; ring

/-- Explicit linear formula for `radialShiftFun` on `[0, w₀]`. -/
theorem radialShiftFun_of_mem_pos {w₀ : ℝ} (hw₀ : 0 < w₀) (s : ℝ) {r : ℝ}
    (h1 : 0 ≤ r) (h2 : r ≤ w₀) :
    radialShiftFun w₀ s r = (1 + s) * r - s * w₀ := by
  have ha : 0 ≤ 1 - r / w₀ := by rw [sub_nonneg, div_le_one hw₀]; exact h2
  have hb : 1 - r / w₀ ≤ 1 + r / (2 * w₀) := by
    have : 0 ≤ r / (2 * w₀) := div_nonneg h1 (by positivity)
    have : 0 ≤ r / w₀ := div_nonneg h1 hw₀.le
    linarith
  rw [radialShiftFun, min_eq_right hb, max_eq_right ha]
  field_simp [hw₀.ne']; ring

/-- Nonpositive radii are shifted to `≤ -s * w₀`. -/
theorem radialShiftFun_nonpos {w₀ : ℝ} (hw₀ : 0 < w₀) {s : ℝ} (hs : s ∈ I) {r : ℝ} (hr : r ≤ 0) :
    radialShiftFun w₀ s r ≤ -s * w₀ := by
  by_cases h1 : r ≤ -2 * w₀
  · rw [radialShiftFun_of_le hw₀ s h1]; nlinarith [hs.2]
  · push Not at h1
    rw [radialShiftFun_of_mem_neg hw₀ s h1.le hr]
    have hpos : 0 ≤ 1 - s / 2 := by linarith [hs.2]
    nlinarith

/-- At `s = 1`, `radialShiftFun` maps `[0, ∞)` onto `[-w₀, ∞)`. -/
theorem radialShiftFun_one_nonneg_iff {w₀ : ℝ} (hw₀ : 0 < w₀) (r : ℝ) :
    -w₀ ≤ radialShiftFun w₀ 1 r ↔ 0 ≤ r := by
  constructor
  · intro h
    by_contra hr; push Not at hr
    by_cases h1 : r ≤ -2 * w₀
    · rw [radialShiftFun_of_le hw₀ 1 h1] at h; linarith
    · push Not at h1
      rw [radialShiftFun_of_mem_neg hw₀ 1 h1.le hr.le] at h; linarith
  · intro hr
    by_cases h2 : w₀ ≤ r
    · rw [radialShiftFun_of_ge hw₀ 1 h2]; linarith
    · push Not at h2
      rw [radialShiftFun_of_mem_pos hw₀ 1 hr h2.le]; linarith

/-- At `s = 1`, `radialShiftFun` maps `(0, ∞)` onto `(-w₀, ∞)`. -/
theorem radialShiftFun_one_pos_iff {w₀ : ℝ} (hw₀ : 0 < w₀) (r : ℝ) :
    -w₀ < radialShiftFun w₀ 1 r ↔ 0 < r := by
  constructor
  · intro h
    by_contra hr; push Not at hr
    have hle := radialShiftFun_nonpos hw₀ (s := 1) ⟨zero_le_one, le_rfl⟩ hr
    linarith
  · intro hr
    by_cases h2 : w₀ ≤ r
    · rw [radialShiftFun_of_ge hw₀ 1 h2]; linarith
    · push Not at h2
      rw [radialShiftFun_of_mem_pos hw₀ 1 hr.le h2.le]; linarith

private lemma radialShiftInvFun_radialShiftFun {w₀ : ℝ} (hw₀ : 0 < w₀) {s : ℝ} (hs : s ∈ I)
    (r : ℝ) : radialShiftInvFun w₀ s (radialShiftFun w₀ s r) = r := by
  have hd1 : 0 < 1 - s / 2 := by linarith [hs.2]
  have hd2 : 0 < 1 + s := by linarith [hs.1]
  by_cases h1 : r ≤ -2 * w₀
  · rw [radialShiftFun_of_le hw₀ s h1, radialShiftInvFun]
    have ha : (r + s * w₀) / (1 - s / 2) ≤ r := by rw [div_le_iff₀ hd1]; nlinarith [hs.1]
    exact max_eq_left (le_trans (min_le_left _ _) ha)
  · push Not at h1
    by_cases h2 : r ≤ 0
    · rw [radialShiftFun_of_mem_neg hw₀ s h1.le h2, radialShiftInvFun]
      have hnum : (1 - s / 2) * r - s * w₀ + s * w₀ = (1 - s / 2) * r := by ring
      have ha : ((1 - s / 2) * r - s * w₀ + s * w₀) / (1 - s / 2) = r := by
        rw [hnum, mul_div_cancel_left₀ _ hd1.ne']
      have hb : r ≤ ((1 - s / 2) * r - s * w₀ + s * w₀) / (1 + s) := by
        rw [hnum, le_div_iff₀ hd2]; nlinarith [hs.1]
      have hc : (1 - s / 2) * r - s * w₀ ≤ r := by nlinarith [hs.1]
      rw [ha, min_eq_left hb, max_eq_right hc]
    · push Not at h2
      by_cases h3 : r ≤ w₀
      · rw [radialShiftFun_of_mem_pos hw₀ s h2.le h3, radialShiftInvFun]
        have hnum : (1 + s) * r - s * w₀ + s * w₀ = (1 + s) * r := by ring
        have ha : ((1 + s) * r - s * w₀ + s * w₀) / (1 + s) = r := by
          rw [hnum, mul_div_cancel_left₀ _ hd2.ne']
        have hb : r ≤ ((1 + s) * r - s * w₀ + s * w₀) / (1 - s / 2) := by
          rw [hnum, le_div_iff₀ hd1]; nlinarith [hs.1]
        have hc : (1 + s) * r - s * w₀ ≤ r := by nlinarith [hs.1]
        rw [ha, min_eq_right hb, max_eq_right hc]
      · push Not at h3
        rw [radialShiftFun_of_ge hw₀ s h3.le, radialShiftInvFun]
        have ha : (r + s * w₀) / (1 + s) ≤ r := by rw [div_le_iff₀ hd2]; nlinarith [hs.1]
        exact max_eq_left (le_trans (min_le_right _ _) ha)

private lemma radialShiftFun_radialShiftInvFun {w₀ : ℝ} (hw₀ : 0 < w₀) {s : ℝ} (hs : s ∈ I)
    (y : ℝ) : radialShiftFun w₀ s (radialShiftInvFun w₀ s y) = y := by
  have hd1 : 0 < 1 - s / 2 := by linarith [hs.2]
  have hd2 : 0 < 1 + s := by linarith [hs.1]
  by_cases h1 : y ≤ -2 * w₀
  · have ha : (y + s * w₀) / (1 - s / 2) ≤ y := by rw [div_le_iff₀ hd1]; nlinarith [hs.1]
    have hinv : radialShiftInvFun w₀ s y = y := by
      rw [radialShiftInvFun]; exact max_eq_left (le_trans (min_le_left _ _) ha)
    rw [hinv, radialShiftFun_of_le hw₀ s h1]
  · push Not at h1
    by_cases h2 : y ≤ -s * w₀
    · have hle : (y + s * w₀) / (1 - s / 2) ≤ (y + s * w₀) / (1 + s) := by
        rw [div_le_div_iff₀ hd1 hd2]; nlinarith [hs.1]
      have hge : y ≤ (y + s * w₀) / (1 - s / 2) := by rw [le_div_iff₀ hd1]; nlinarith [hs.1]
      have hinv : radialShiftInvFun w₀ s y = (y + s * w₀) / (1 - s / 2) := by
        rw [radialShiftInvFun, min_eq_left hle, max_eq_right hge]
      rw [hinv, radialShiftFun_of_mem_neg hw₀ s
        ((le_div_iff₀ hd1).mpr (by nlinarith [hs.1]))
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hd1.le)]
      have hd1' : 2 - s ≠ 0 := by linarith [hs.2]
      field_simp [hd1.ne', hd1']; ring
    · push Not at h2
      by_cases h3 : y ≤ w₀
      · have hle : (y + s * w₀) / (1 + s) ≤ (y + s * w₀) / (1 - s / 2) := by
          rw [div_le_div_iff₀ hd2 hd1]; nlinarith [hs.1]
        have hge : y ≤ (y + s * w₀) / (1 + s) := by rw [le_div_iff₀ hd2]; nlinarith [hs.1]
        have hinv : radialShiftInvFun w₀ s y = (y + s * w₀) / (1 + s) := by
          rw [radialShiftInvFun, min_eq_right hle, max_eq_right hge]
        rw [hinv, radialShiftFun_of_mem_pos hw₀ s
          (div_nonneg (by linarith) hd2.le)
          ((div_le_iff₀ hd2).mpr (by nlinarith [hs.1]))]
        field_simp [hd2.ne']; ring
      · push Not at h3
        have ha : (y + s * w₀) / (1 + s) ≤ y := by rw [div_le_iff₀ hd2]; nlinarith [hs.1]
        have hinv : radialShiftInvFun w₀ s y = y := by
          rw [radialShiftInvFun]; exact max_eq_left (le_trans (min_le_right _ _) ha)
        rw [hinv, radialShiftFun_of_ge hw₀ s h3.le]

/-- **Radial Fermi collar-shift ambient isotopy** along `geodesicLine l`: shifts Fermi coordinate
`r ∈ [0, w₀]` onto `[-s * w₀, w₀]` while fixing `r ≤ -2 * w₀` and `r ≥ w₀` pointwise and commuting
with every hyperbolic translation along `l`. -/
def fermiRadialShiftIsotopy (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀) :
    TauCeti.AmbientIsotopy ℍ := by
  let fwd : I × ℍ → ℍ := fun p ↦
    let q := (fermiCoord l).symm p.2
    fermiCoord l (q.1, radialShiftFun w₀ p.1 q.2)
  let inv : I × ℍ → ℍ := fun p ↦
    let q := (fermiCoord l).symm p.2
    fermiCoord l (q.1, radialShiftInvFun w₀ p.1 q.2)
  have h1 : Continuous (fun p : I × ℍ ↦ ((fermiCoord l).symm p.2).1) :=
    continuous_fst.comp ((fermiCoord l).symm.continuous.comp continuous_snd)
  have h2 : Continuous (fun p : I × ℍ ↦ ((fermiCoord l).symm p.2).2) :=
    continuous_snd.comp ((fermiCoord l).symm.continuous.comp continuous_snd)
  have hs : Continuous (fun p : I × ℍ ↦ (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hcont_fwd : Continuous fwd := by
    have hr : Continuous (fun p : I × ℍ ↦ radialShiftFun w₀ p.1 ((fermiCoord l).symm p.2).2) := by
      unfold radialShiftFun
      exact h2.sub ((hs.mul continuous_const).mul
        (continuous_const.max ((continuous_const.add (h2.div_const _)).min
          (continuous_const.sub (h2.div_const _)))))
    exact (fermiCoord l).continuous.comp (h1.prodMk hr)
  have hcont_inv : Continuous inv := by
    have hr : Continuous (fun p : I × ℍ ↦
        radialShiftInvFun w₀ p.1 ((fermiCoord l).symm p.2).2) := by
      unfold radialShiftInvFun
      exact h2.max (((h2.add (hs.mul continuous_const)).div
        (continuous_const.sub (hs.div_const 2)) (fun p ↦ by dsimp; linarith [p.1.2.2])).min
        ((h2.add (hs.mul continuous_const)).div
          (continuous_const.add hs) (fun p ↦ by dsimp; linarith [p.1.2.1])))
    exact (fermiCoord l).continuous.comp (h1.prodMk hr)
  let totalH : (I × ℍ) ≃ₜ (I × ℍ) :=
    { toFun := fun p ↦ (p.1, fwd p)
      invFun := fun p ↦ (p.1, inv p)
      left_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl <| by
        dsimp only [fwd, inv]
        rw [Homeomorph.symm_apply_apply, radialShiftInvFun_radialShiftFun hw₀ s.2]
        exact (fermiCoord l).apply_symm_apply z
      right_inv := fun ⟨s, z⟩ ↦ Prod.ext rfl <| by
        dsimp only [fwd, inv]
        rw [Homeomorph.symm_apply_apply, radialShiftFun_radialShiftInvFun hw₀ s.2]
        exact (fermiCoord l).apply_symm_apply z
      continuous_toFun := continuous_fst.prodMk hcont_fwd
      continuous_invFun := continuous_fst.prodMk hcont_inv }
  exact
    { toContinuousMap := ⟨fwd, hcont_fwd⟩
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun z ↦ by
        dsimp only [fwd]
        rw [Set.Icc.coe_zero, radialShiftFun_zero, Prod.mk.eta, Homeomorph.apply_symm_apply] }

/-- Evaluation of `fermiRadialShiftIsotopy` in Fermi coordinates. -/
theorem fermiRadialShiftIsotopy_apply_fermiCoord (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (s : I) (t r : ℝ) :
    (fermiRadialShiftIsotopy l hw₀).toContinuousMap (s, fermiCoord l (t, r)) =
      fermiCoord l (t, radialShiftFun w₀ s r) := by
  change fermiCoord l (((fermiCoord l).symm (fermiCoord l (t, r))).1,
    radialShiftFun w₀ s ((fermiCoord l).symm (fermiCoord l (t, r))).2) = _
  rw [Homeomorph.symm_apply_apply]

/-- `fermiRadialShiftIsotopy` fixes points at distance `≥ 2 * w₀` from `geodesicLine l`. -/
theorem fermiRadialShiftIsotopy_eq_self_of_le_infDist (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (s : I) {z : ℍ} (hz : 2 * w₀ ≤ Metric.infDist z (Set.range (geodesicLine l))) :
    (fermiRadialShiftIsotopy l hw₀).toContinuousMap (s, z) = z := by
  rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
  have hzeq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine] at hz
  rw [← hzeq, fermiRadialShiftIsotopy_apply_fermiCoord]
  rcases le_abs.mp hz with hpos | hneg
  · rw [radialShiftFun_of_ge hw₀ s (by linarith)]
  · rw [radialShiftFun_of_le hw₀ s (by linarith)]

/-- `fermiRadialShiftIsotopy` fixes points in `leftHalfPlane l` at distance `≥ w₀` from `l`. -/
theorem fermiRadialShiftIsotopy_eq_self_of_left_ge (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (s : I) {z : ℍ} (hl : z ∈ leftHalfPlane l)
    (hz : w₀ ≤ Metric.infDist z (Set.range (geodesicLine l))) :
    (fermiRadialShiftIsotopy l hw₀).toContinuousMap (s, z) = z := by
  rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
  have hzeq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, fermiCoord_mem_leftHalfPlane_iff] at hl
  rw [← hzeq, infDist_fermiCoord_range_geodesicLine, abs_of_pos hl] at hz
  rw [← hzeq, fermiRadialShiftIsotopy_apply_fermiCoord, radialShiftFun_of_ge hw₀ s hz]

/-- `fermiRadialShiftIsotopy` commutes with every hyperbolic translation along `l`. -/
theorem fermiRadialShiftIsotopy_comm_conj_dilation (l : PSL(2, ℝ)) {w₀ : ℝ} (hw₀ : 0 < w₀)
    (τ : ℝ) (s : I) (z : ℍ) :
    (fermiRadialShiftIsotopy l hw₀).toContinuousMap
        (s, (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) * l⁻¹) • z) =
      (l * ((dilation τ : SL(2, ℝ)) : PSL(2, ℝ)) * l⁻¹) •
        (fermiRadialShiftIsotopy l hw₀).toContinuousMap (s, z) := by
  rcases hp : (fermiCoord l).symm z with ⟨t, r⟩
  have hzeq : fermiCoord l (t, r) = z := by rw [← hp, Homeomorph.apply_symm_apply]
  rw [← hzeq, ← fermiCoord_add_fst, fermiRadialShiftIsotopy_apply_fermiCoord,
    fermiRadialShiftIsotopy_apply_fermiCoord, fermiCoord_add_fst]

/-- **Collar-conjugation reduction**: if `H` is a `G`-equivariant ambient isotopy keeping
`(interior P)ᶜ` inside `(interior P)ᶜ` at all times and mapping `(interior P)ᶜ` into
`(interior P_ext)ᶜ` at time `1`, then any `G`-equivariant `f : ℍ ≃ₜ ℍ` fixing `(interior P)ᶜ`
pointwise that admits a `G`-equivariant ambient isotopy to `id` fixing `(interior P_ext)ᶜ`
pointwise also admits a `G`-equivariant ambient isotopy to `id` fixing `(interior P)ᶜ`
pointwise. -/
theorem exists_equivariant_isotopy_rel_of_collarExtension
    (G : Subgroup PSL(2, ℝ)) {P P_ext : Set ℍ} (H : TauCeti.AmbientIsotopy ℍ)
    (hH_eq : IsEquivariantAmbientIsotopy G H)
    (hH_out : ∀ (s : I) (z : ℍ), z ∉ interior P → H.toContinuousMap (s, z) ∉ interior P)
    (hH_final : ∀ (z : ℍ), z ∉ interior P → H.finalHomeomorph z ∉ interior P_ext)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (g : G) (z : ℍ), f (g • z) = g • f z)
    (hf_out : ∀ z : ℍ, z ∉ interior P → f z = z)
    (Φ_ext : TauCeti.AmbientIsotopy ℍ) (hΦ_eq : IsEquivariantAmbientIsotopy G Φ_ext)
    (hΦ_out : ∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ_ext.toContinuousMap (s, z) = z)
    (hΦ_final : Φ_ext.finalHomeomorph = f) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P → Φ.toContinuousMap (s, z) = z) ∧
      Φ.finalHomeomorph = f := by
  let K : TauCeti.AmbientIsotopy ℍ := (H.conj f).trans H.symm
  have hK_eq : IsEquivariantAmbientIsotopy G K := (hH_eq.conj hf_eq).trans hH_eq.symm
  have hK_out : ∀ (s : I) (z : ℍ), z ∉ interior P → K.toContinuousMap (s, z) = z := by
    intro s z hz
    have hfinv : f.symm z = z := f.injective (by rw [f.apply_symm_apply, hf_out z hz])
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.conj_apply,
      hfinv, hf_out _ (hH_out s z hz), H.symm_apply_apply_slice]
  have hK_symm_out : ∀ (s : I) (z : ℍ), z ∉ interior P → K.symm.toContinuousMap (s, z) = z := by
    intro s z hz
    conv_lhs => rw [← hK_out s z hz]
    exact K.symm_apply_apply_slice s z
  have hH1_eq : ∀ (g : G) (z : ℍ), H.finalHomeomorph (g • z) = g • H.finalHomeomorph z := by
    intro g z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def G H).mp hH_eq 1 g z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hH1_symm_eq : ∀ (g : G) (z : ℍ),
      H.finalHomeomorph.symm (g • z) = g • H.finalHomeomorph.symm z := fun g z ↦
    H.finalHomeomorph.injective (by
      rw [H.finalHomeomorph.apply_symm_apply, hH1_eq, H.finalHomeomorph.apply_symm_apply])
  let Φ : TauCeti.AmbientIsotopy ℍ := (Φ_ext.conj H.finalHomeomorph.symm).trans K.symm
  refine ⟨Φ, (hΦ_eq.conj hH1_symm_eq).trans hK_eq.symm, fun s z hz ↦ ?_, ?_⟩
  · rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.conj_apply,
      Homeomorph.symm_symm, hΦ_out s _ (hH_final z hz), H.finalHomeomorph.symm_apply_apply,
      hK_symm_out s z hz]
  · apply Homeomorph.ext; intro z
    have hK_fin : K.finalHomeomorph = (f.symm.trans H.finalHomeomorph).trans
        (f.trans H.finalHomeomorph.symm) := by
      apply Homeomorph.ext; intro w
      have h1 : H.symm.finalHomeomorph = H.finalHomeomorph.symm := by
        apply Homeomorph.ext; intro y; apply H.finalHomeomorph.injective
        rw [H.finalHomeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
          TauCeti.AmbientIsotopy.final_apply, H.apply_symm_apply_slice]
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, h1,
        TauCeti.AmbientIsotopy.finalHomeomorph_conj]
      rfl
    have hKsymm_fin : K.symm.finalHomeomorph = K.finalHomeomorph.symm := by
      apply Homeomorph.ext; intro y; apply K.finalHomeomorph.injective
      rw [K.finalHomeomorph.apply_symm_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply, K.apply_symm_apply_slice]
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply, hKsymm_fin,
      TauCeti.AmbientIsotopy.finalHomeomorph_conj, Homeomorph.mul_apply, Homeomorph.mul_apply,
      Homeomorph.inv_apply, Homeomorph.symm_symm, hΦ_final]
    apply K.finalHomeomorph.injective
    rw [K.finalHomeomorph.apply_symm_apply, hK_fin]
    simp

end CollarConjugation

/-! ### 2. Seam Parametrization, Transverse Invariant, and Half-Plane Geometry -/

section SeamGeometry

/-- Linear arc-length parametrization of the geodesic segment `[a, b]` along `geodesicLine m`. -/
def seamParam (m : PSL(2, ℝ)) (a b : ℝ) (t : I) : ℍ :=
  geodesicLine m (a + (t : ℝ) * (b - a))

/-- Unfolding lemma for `seamParam`. -/
theorem seamParam_def (m : PSL(2, ℝ)) (a b : ℝ) (t : I) :
    seamParam m a b t = geodesicLine m (a + (t : ℝ) * (b - a)) := by rfl

/-- The closed geodesic segment `geodesicLine m '' Icc a b`. -/
def seamArc (m : PSL(2, ℝ)) (a b : ℝ) : Set ℍ :=
  geodesicLine m '' Icc a b

/-- Unfolding lemma for `seamArc`. -/
theorem seamArc_def (m : PSL(2, ℝ)) (a b : ℝ) :
    seamArc m a b = geodesicLine m '' Icc a b := by rfl

/-- `seamParam` is continuous. -/
theorem continuous_seamParam (m : PSL(2, ℝ)) (a b : ℝ) : Continuous (seamParam m a b) :=
  (isometry_geodesicLine m).continuous.comp
    (continuous_const.add (continuous_subtype_val.mul continuous_const))

/-- `seamParam m a b` is injective when `a < b`. -/
theorem injective_seamParam (m : PSL(2, ℝ)) {a b : ℝ} (hab : a < b) :
    Injective (seamParam m a b) := fun t₁ t₂ h ↦ by
  have h1 := geodesicLine_injective m h
  have h2 : ((t₁ : ℝ) - (t₂ : ℝ)) * (b - a) = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hab.ne')))

/-- The range of `seamParam m a b` is `seamArc m a b`. -/
theorem range_seamParam (m : PSL(2, ℝ)) {a b : ℝ} (hab : a < b) :
    Set.range (seamParam m a b) = seamArc m a b := by
  ext z; simp only [mem_range, seamParam, seamArc, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨a + (t : ℝ) * (b - a), ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨(s - a) / (b - a), div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right h2 a)⟩, ?_⟩
    dsimp only; rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne'), add_sub_cancel]

/-- `seamArc m a b` coincides with `geodesicSegment (geodesicLine m a) (geodesicLine m b)`. -/
theorem seamArc_eq_geodesicSegment (m : PSL(2, ℝ)) {a b : ℝ} (hab : a ≤ b) :
    seamArc m a b = geodesicSegment (geodesicLine m a) (geodesicLine m b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · ext z; simp [seamArc, geodesicSegment_self]
  · have hdist : dist (geodesicLine m a) (geodesicLine m b) = b - a := by
      rw [(isometry_geodesicLine m).dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    have hne : geodesicLine m a ≠ geodesicLine m b := fun h ↦ hlt.ne (geodesicLine_injective m h)
    have hgb_ft := isGeodesicFromTo_geodesicBetween hne
    have hma_ft : IsGeodesicFromTo (m * ((dilation a : SL(2, ℝ)) : PSL(2, ℝ)))
        (.inl (geodesicLine m a)) (.inl (geodesicLine m b)) :=
      isGeodesicFromTo_inl_inl.mpr ⟨0, b - a, sub_pos.mpr hlt,
        by rw [geodesicLine_mul_dilation, add_zero],
        by rw [geodesicLine_mul_dilation, add_sub_cancel]⟩
    obtain ⟨s₀, hs₀⟩ := hma_ft.exists_eq_mul_dilation hgb_ft
    have hs₀_zero : s₀ = 0 := by
      have h0 := geodesicLine_geodesicBetween_zero (geodesicLine m a) (geodesicLine m b)
      rw [hs₀, geodesicLine_mul_dilation, geodesicLine_mul_dilation, add_zero] at h0
      linarith [geodesicLine_injective m h0]
    have hgb : geodesicBetween (geodesicLine m a) (geodesicLine m b) =
        m * ((dilation a : SL(2, ℝ)) : PSL(2, ℝ)) := by
      rw [hs₀, hs₀_zero, Matrix.SpecialLinearGroup.dilation_zero]; simp
    ext z; rw [mem_geodesicSegment_iff, hgb, hdist, seamArc]
    constructor
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨s - a, ⟨sub_nonneg.mpr h1, sub_le_sub_right h2 a⟩, by
        rw [geodesicLine_mul_dilation, add_sub_cancel]⟩
    · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
      exact ⟨a + s, ⟨by linarith, by linarith⟩, by rw [geodesicLine_mul_dilation]⟩

/-- The Klein image of `seamArc m a b` is the Euclidean segment between its Klein endpoints. -/
theorem image_kleinVal_seamArc (m : PSL(2, ℝ)) {a b : ℝ} (hab : a ≤ b) :
    kleinVal '' seamArc m a b =
      segment ℝ (kleinVal (geodesicLine m a)) (kleinVal (geodesicLine m b)) := by
  rw [seamArc_eq_geodesicSegment m hab]
  exact image_kleinHomeomorph_geodesicSegment (geodesicLine m a) (geodesicLine m b)

/-- Transverse seam-map invariant maintained through Steps A, B, and C:
`f` is `G`-equivariant, fixes `(interior P_ext)ᶜ ∪ M` and both outer stubs of `m̂` pointwise,
leaves `p₀ = geodesicLine m (-η)` and arrives at `p₁ = geodesicLine m (L_m + η)` along straight
Klein segments in `leftHalfPlane m`, and crosses `⋃ g : G, g • m̂` on `Ioo (0 : I) 1` in finitely
many points, each locally a straight Klein segment crossing transversely. -/
def IsTransverseSeamMap (G : Subgroup PSL(2, ℝ)) (P_ext M : Set ℍ) (m : PSL(2, ℝ))
    (L_m w₀ η : ℝ) (f : ℍ ≃ₜ ℍ) : Prop :=
  let mhat := seamArc m (-w₀) (L_m + w₀)
  let α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  let p₀ : ℍ := geodesicLine m (-η)
  let p₁ : ℍ := geodesicLine m (L_m + η)
  (∀ (g : G) (z : ℍ), f (g • z) = g • f z) ∧
  (∀ z : ℍ, z ∉ interior P_ext → f z = z) ∧
  (∀ z ∈ M, f z = z) ∧
  (∀ t : ℝ, t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) →
    f (geodesicLine m t) = geodesicLine m t) ∧
  (∃ u₀ ∈ ball (0 : ℂ) 1, ∃ r₀ > (0 : ℝ),
    0 < TauCeti.cross2 (chordEnd m - chordStart m) (u₀ - chordStart m) ∧
    ball (kleinVal p₀) r₀ ∩ Set.range (kleinVal ∘ α) =
      ball (kleinVal p₀) r₀ ∩ segment ℝ (kleinVal p₀) u₀) ∧
  (∃ u₁ ∈ ball (0 : ℂ) 1, ∃ r₁ > (0 : ℝ),
    0 < TauCeti.cross2 (chordEnd m - chordStart m) (u₁ - chordStart m) ∧
    ball (kleinVal p₁) r₁ ∩ Set.range (kleinVal ∘ α) =
      ball (kleinVal p₁) r₁ ∩ segment ℝ u₁ (kleinVal p₁)) ∧
  {t : I | t ∈ Ioo (0 : I) 1 ∧ ∃ g : G, α t ∈ g • mhat}.Finite ∧
  (∀ t ∈ Ioo (0 : I) 1, ∀ g : G, α t ∈ g • mhat →
    ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
      TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
        (u - chordStart ((g : PSL(2, ℝ)) * m)) < 0 ∧
      0 < TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
        (v - chordStart ((g : PSL(2, ℝ)) * m)) ∧
      ball (kleinVal (α t)) r ∩ Set.range (kleinVal ∘ α) =
        ball (kleinVal (α t)) r ∩ segment ℝ u v)

/-- Unfolding lemma for `IsTransverseSeamMap`. -/
theorem isTransverseSeamMap_def (G : Subgroup PSL(2, ℝ)) (P_ext M : Set ℍ) (m : PSL(2, ℝ))
    (L_m w₀ η : ℝ) (f : ℍ ≃ₜ ℍ) :
    IsTransverseSeamMap G P_ext M m L_m w₀ η f ↔
      let mhat := seamArc m (-w₀) (L_m + w₀)
      let α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
      let p₀ : ℍ := geodesicLine m (-η)
      let p₁ : ℍ := geodesicLine m (L_m + η)
      (∀ (g : G) (z : ℍ), f (g • z) = g • f z) ∧
      (∀ z : ℍ, z ∉ interior P_ext → f z = z) ∧
      (∀ z ∈ M, f z = z) ∧
      (∀ t : ℝ, t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) →
        f (geodesicLine m t) = geodesicLine m t) ∧
      (∃ u₀ ∈ ball (0 : ℂ) 1, ∃ r₀ > (0 : ℝ),
        0 < TauCeti.cross2 (chordEnd m - chordStart m) (u₀ - chordStart m) ∧
        ball (kleinVal p₀) r₀ ∩ Set.range (kleinVal ∘ α) =
          ball (kleinVal p₀) r₀ ∩ segment ℝ (kleinVal p₀) u₀) ∧
      (∃ u₁ ∈ ball (0 : ℂ) 1, ∃ r₁ > (0 : ℝ),
        0 < TauCeti.cross2 (chordEnd m - chordStart m) (u₁ - chordStart m) ∧
        ball (kleinVal p₁) r₁ ∩ Set.range (kleinVal ∘ α) =
          ball (kleinVal p₁) r₁ ∩ segment ℝ u₁ (kleinVal p₁)) ∧
      {t : I | t ∈ Ioo (0 : I) 1 ∧ ∃ g : G, α t ∈ g • mhat}.Finite ∧
      (∀ t ∈ Ioo (0 : I) 1, ∀ g : G, α t ∈ g • mhat →
        ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
          TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
            (u - chordStart ((g : PSL(2, ℝ)) * m)) < 0 ∧
          0 < TauCeti.cross2 (chordEnd ((g : PSL(2, ℝ)) * m) - chordStart ((g : PSL(2, ℝ)) * m))
            (v - chordStart ((g : PSL(2, ℝ)) * m)) ∧
          ball (kleinVal (α t)) r ∩ Set.range (kleinVal ∘ α) =
            ball (kleinVal (α t)) r ∩ segment ℝ u v) := Iff.rfl

/-- First Fermi coordinate inequality characterized by the orthogonal geodesic's left half-plane. -/
theorem fermiCoord_fst_gt_iff_mem_leftHalfPlane (m : PSL(2, ℝ)) (t₀ t r : ℝ) :
    t₀ < t ↔
      fermiCoord m (t, r) ∈
        leftHalfPlane (m * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) *
          ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ))) := by
  have hshift : fermiCoord m (t, r) =
      (m * ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ))) • fermiCoord 1 (t - t₀, r) := by
    rw [mul_smul, fermiCoord_apply, fermiCoord_apply, one_smul]
    have h1 : fermiCoord 1 (t, r) =
        ((dilation t₀ : SL(2, ℝ)) : PSL(2, ℝ)) • fermiCoord 1 (t - t₀, r) := by
      have := fermiCoord_add_fst 1 (t - t₀) t₀ r
      rw [sub_add_cancel, one_mul, inv_one, mul_one] at this; exact this
    simpa [fermiCoord_apply] using congrArg (m • ·) h1
  rw [hshift, ← smul_leftHalfPlane, Set.smul_mem_smul_set_iff]
  have hrot : ∀ z : ℍ, z ∈ leftHalfPlane ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ)) ↔
      1 < Complex.normSq (z : ℂ) := by
    intro z
    rw [mem_leftHalfPlane_iff_sideForm_neg]
    have hc : Real.cos (-Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_four]
    have hs : Real.sin (-Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_four]
    have hne : Real.sqrt 2 / 2 ≠ 0 := by positivity
    have h0 : ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ)) • ((0 : ℝ) : OnePoint ℝ) =
        ((-1 : ℝ) : OnePoint ℝ) := by
      rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
      simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs, hne]
    have hinf : ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ)) • (∞ : OnePoint ℝ) =
        ((1 : ℝ) : OnePoint ℝ) := by
      rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
      simp [Matrix.SpecialLinearGroup.coe_rotation, hc, hs, hne]
    obtain ⟨κ, hκ, hform⟩ := exists_sideForm_eq_of_smul_zero_of_smul_infty h0 hinf
    rw [hform]
    have h00 : (((-1 + 1 : ℝ) / 2 : ℝ) : ℂ) = 0 := by norm_num
    have hsimp : κ * (1 - -1) * (((1 - -1) / 2) ^ 2 -
        Complex.normSq ((z : ℂ) - ((-1 + 1) / 2 : ℝ))) =
        2 * κ * (1 - Complex.normSq (z : ℂ)) := by rw [h00, sub_zero]; ring
    rw [hsimp]
    constructor <;> intro h <;> nlinarith
  rw [hrot]
  set z : ℍ := fermiCoord 1 (t - t₀, r)
  have hc1 := cosh_dist_fermiCoord_geodesicLine 1 (t - t₀) r 1
  have hc2 := cosh_dist_fermiCoord_geodesicLine 1 (t - t₀) r (-1)
  have hcd : ∀ s : ℝ, Real.cosh (dist z (geodesicLine 1 s)) =
      (Complex.normSq (z : ℂ) + Real.exp s ^ 2) / (2 * z.im * Real.exp s) := by
    intro s
    rw [UpperHalfPlane.cosh_dist]
    have hgl := geodesicLine_one_apply s
    have him : (geodesicLine (1 : PSL(2, ℝ)) s).im = Real.exp s := by rw [hgl]; rfl
    have hre : (geodesicLine (1 : PSL(2, ℝ)) s).re = 0 := by rw [hgl]; rfl
    have hy : 0 < z.im := UpperHalfPlane.im_pos z
    have he : 0 < Real.exp s := Real.exp_pos s
    rw [him, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, hre, him, sub_zero,
      Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    field_simp [hy.ne', he.ne']; ring
  have hdiff : Real.cosh (dist z (geodesicLine 1 (-1))) - Real.cosh (dist z (geodesicLine 1 1)) =
      (Real.exp 1 - Real.exp (-1)) * (Complex.normSq (z : ℂ) - 1) / (2 * z.im) := by
    rw [hcd 1, hcd (-1)]
    have hy : 0 < z.im := UpperHalfPlane.im_pos z
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have he2 : 0 < Real.exp (-1) := Real.exp_pos (-1)
    have hprod : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    field_simp [hy.ne', he1.ne', he2.ne']
    have h1 : Real.exp (-1) ^ 2 * Real.exp 1 = Real.exp (-1) := by
      calc Real.exp (-1) ^ 2 * Real.exp 1 = Real.exp (-1) * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = Real.exp (-1) := by rw [hprod, mul_one]
    have h2 : Real.exp (-1) * Real.exp 1 ^ 2 = Real.exp 1 := by
      calc Real.exp (-1) * Real.exp 1 ^ 2 = Real.exp 1 * (Real.exp 1 * Real.exp (-1)) := by ring
        _ = Real.exp 1 := by rw [hprod, mul_one]
    have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [mul_comm, hprod]
    linear_combination h1 - h2 - (Real.exp 1 - Real.exp (-1)) * (Complex.normSq (z : ℂ) - 1) * h3
  have hdiff2 : Real.cosh (dist z (geodesicLine 1 (-1))) - Real.cosh (dist z (geodesicLine 1 1)) =
      2 * Real.sinh (t - t₀) * Real.sinh 1 * Real.cosh r := by
    rw [hc1, hc2, sub_neg_eq_add, Real.cosh_add (t - t₀) 1, Real.cosh_sub (t - t₀) 1]; ring
  have he_lt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
  have hsh1 : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
  have hcr : 0 < Real.cosh r := Real.cosh_pos r
  have hy : 0 < z.im := UpperHalfPlane.im_pos z
  have hpos_lhs : (0 : ℝ) < (Real.exp 1 - Real.exp (-1)) / (2 * z.im) := by positivity
  have heq_mul : (Real.exp 1 - Real.exp (-1)) / (2 * z.im) * (Complex.normSq (z : ℂ) - 1) =
      2 * Real.sinh 1 * Real.cosh r * Real.sinh (t - t₀) := by
    have := hdiff.symm.trans hdiff2; ring_nf at this ⊢; linarith
  have hiff_sinh : 0 < Real.sinh (t - t₀) ↔ 0 < Complex.normSq (z : ℂ) - 1 := by
    constructor <;> intro h <;> by_contra hle <;> push Not at hle
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hpos_lhs.le hle
      have h2 : 0 < 2 * Real.sinh 1 * Real.cosh r * Real.sinh (t - t₀) := by positivity
      linarith
    · have h1 := mul_nonpos_of_nonneg_of_nonpos
        (show (0 : ℝ) ≤ 2 * Real.sinh 1 * Real.cosh r by positivity) hle
      have h2 := mul_pos hpos_lhs h; linarith
  exact sub_pos.symm.trans (Real.sinh_pos_iff.symm.trans (hiff_sinh.trans sub_pos))

/-- An open segment from a point on a Klein chord into its left half-disk stays in that
half-disk. -/
theorem openSegment_subset_kleinVal_leftHalfPlane {k : PSL(2, ℝ)} {p b : ℂ}
    (hp : p ∈ ball (0 : ℂ) 1)
    (hp0 : TauCeti.cross2 (chordEnd k - chordStart k) (p - chordStart k) = 0)
    (hb : b ∈ kleinVal '' leftHalfPlane k) :
    openSegment ℝ p b ⊆ kleinVal '' leftHalfPlane k := by
  have heq : kleinVal '' leftHalfPlane k =
      {u ∈ ball (0 : ℂ) 1 |
        0 < TauCeti.cross2 (chordEnd k - chordStart k) (u - chordStart k)} :=
    image_kleinHomeomorph_leftHalfPlane k
  rw [heq] at hb ⊢
  rintro w ⟨a, c, ha, hc, hac, rfl⟩
  refine ⟨convex_ball (0 : ℂ) 1 hp hb.1 ha.le hc.le hac, ?_⟩
  have hlin : TauCeti.cross2 (chordEnd k - chordStart k) (a • p + c • b - chordStart k) =
      a * TauCeti.cross2 (chordEnd k - chordStart k) (p - chordStart k) +
      c * TauCeti.cross2 (chordEnd k - chordStart k) (b - chordStart k) := by
    simp only [TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination ((chordEnd k).re - (chordStart k).re) * (chordStart k).im * hac -
      ((chordEnd k).im - (chordStart k).im) * (chordStart k).re * hac
  rw [hlin, hp0, mul_zero, zero_add]
  exact mul_pos hc hb.2

/-- Positive metric separation between disjoint compact and closed subsets of a metric space. -/
theorem exists_pos_le_dist_compact_closed {X : Type*} [MetricSpace X]
    {K F : Set X} (hK : IsCompact K) (hF : IsClosed F) (hdisj : Disjoint K F) :
    ∃ r > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ F, r ≤ dist x y := by
  by_cases hKne : K.Nonempty
  · by_cases hFne : F.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt F).continuousOn
      have hx₀F : x₀ ∉ F := Set.disjoint_left.mp hdisj hx₀
      have hpos : 0 < Metric.infDist x₀ F := (hF.notMem_iff_infDist_pos hFne).mp hx₀F
      exact ⟨Metric.infDist x₀ F, hpos, fun x hx y hy ↦
        (hmin hx).trans (Metric.infDist_le_dist_of_mem hy)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hFne
      exact ⟨1, zero_lt_one, fun _ _ _ hy ↦ absurd (hFne ▸ hy) (Set.notMem_empty _)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun _ hx _ _ ↦ absurd (hKne ▸ hx) (Set.notMem_empty _)⟩

/-- The `G`-translates of any compact subset of `ℍ` form a locally finite family. -/
theorem locallyFinite_smul_compact_seam (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {K : Set ℍ} (hK : IsCompact K) : LocallyFinite (fun g : G ↦ g • K) := by
  have : LocallyCompactSpace ℍ := UpperHalfPlane.isOpenEmbedding_coe.locallyCompactSpace
  intro z
  obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds z
  refine ⟨V, hV_nhds, ?_⟩
  have hfin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK hV_comp
  exact hfin.subset fun g hg ↦ by
    simpa only [Set.mem_ofPred_eq, Set.not_disjoint_iff_nonempty_inter, Set.image_smul] using hg

/-- The union of all non-identity `G`-translates of a compact subset of `ℍ` is closed. -/
theorem isClosed_iUnion_ne_one (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {K : Set ℍ} (hK : IsCompact K) : IsClosed (⋃ (g : G) (_ : g ≠ 1), g • K) := by
  have hloc : LocallyFinite (fun g : {g : G // g ≠ 1} ↦ g.1 • K) :=
    (locallyFinite_smul_compact_seam G hK).comp_injective Subtype.val_injective
  have heq : (⋃ (g : G) (_ : g ≠ 1), g • K) = ⋃ g : {g : G // g ≠ 1}, g.1 • K := by
    ext z; simp
  rw [heq]
  exact hloc.isClosed_iUnion fun g ↦ (hK.image (continuous_const_smul g.1)).isClosed

/-- Existence of a thin Fermi rectangle around `seamArc m (-η) (L_m + η)` lying inside
`interior P_ext`, disjoint from `M`, and disjoint from all non-identity `G`-translates. -/
theorem exists_fermiRect_disjoint (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {P_ext M : Set ℍ} (hM_closed : IsClosed M) (m : PSL(2, ℝ)) {L_m w₀ η ε₀ : ℝ}
    (hη : 0 < η) (hηw : η < w₀) (hε₀ : 0 < ε₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀))) :
    ∃ ε > (0 : ℝ), ε < min ε₀ (η / 2) ∧
      let R := fermiCoord m '' (Icc (-η) (L_m + η) ×ˢ Icc (-ε) ε)
      R ⊆ interior P_ext ∧ Disjoint R M ∧
      (∀ g : G, g ≠ 1 → Disjoint (g • R) R) ∧
      (∀ g : G, g ≠ 1 → Disjoint R (g • seamArc m (-w₀) (L_m + w₀))) := by
  set mhat := seamArc m (-w₀) (L_m + w₀)
  set mmid := seamArc m (-η) (L_m + η)
  have hmhat_cpt : IsCompact mhat := isCompact_Icc.image (isometry_geodesicLine m).continuous
  have hmmid_cpt : IsCompact mmid := isCompact_Icc.image (isometry_geodesicLine m).continuous
  have hmmid_sub_mhat : mmid ⊆ mhat :=
    Set.image_mono (Icc_subset_Icc (by linarith) (by linarith))
  have hmmid_sub_int : mmid ⊆ interior P_ext :=
    (Set.image_mono (Icc_subset_Ioo (by linarith) (by linarith))).trans hm_in
  obtain ⟨r₁, hr₁, hr₁_le⟩ := exists_pos_le_dist_compact_closed hmmid_cpt
    isOpen_interior.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hmmid_sub_int)
  obtain ⟨r₂, hr₂, hr₂_le⟩ := exists_pos_le_dist_compact_closed hmmid_cpt hM_closed
    (hM_disj.symm.mono_left hmmid_sub_mhat)
  have hcl_other : IsClosed (⋃ (g : G) (_ : g ≠ 1), g • mhat) :=
    isClosed_iUnion_ne_one G hmhat_cpt
  have hdisj_other : Disjoint mmid (⋃ (g : G) (_ : g ≠ 1), g • mhat) := by
    rw [Set.disjoint_iUnion_right]; intro g
    rw [Set.disjoint_iUnion_right]; intro hg
    exact (hm_disj g hg).symm.mono_left hmmid_sub_mhat
  obtain ⟨r₃, hr₃, hr₃_le⟩ := exists_pos_le_dist_compact_closed hmmid_cpt hcl_other hdisj_other
  set ε : ℝ := min (min (ε₀ / 2) (η / 4)) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 3)))
  have hε_pos : 0 < ε := by positivity
  refine ⟨ε, hε_pos, lt_of_le_of_lt (min_le_left _ _) (min_lt_min (half_lt_self hε₀) (by linarith)),
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩
    by_contra hnot
    have h1 := hr₁_le (geodesicLine m t) ⟨t, ht, rfl⟩ (fermiCoord m (t, r)) hnot
    rw [dist_comm, dist_fermiCoord_geodesicLine_self] at h1
    have habs : |r| ≤ ε := abs_le.mpr hr
    linarith [min_le_right (min (ε₀ / 2) (η / 4)) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 3))),
      min_le_left (r₁ / 2) (min (r₂ / 2) (r₃ / 3))]
  · rw [Set.disjoint_left]; rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩ hzM
    have h1 := hr₂_le (geodesicLine m t) ⟨t, ht, rfl⟩ (fermiCoord m (t, r)) hzM
    rw [dist_comm, dist_fermiCoord_geodesicLine_self] at h1
    have habs : |r| ≤ ε := abs_le.mpr hr
    linarith [min_le_right (min (ε₀ / 2) (η / 4)) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 3))),
      min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 3)), min_le_left (r₂ / 2) (r₃ / 3)]
  · intro g hg
    rw [Set.disjoint_left]; rintro z ⟨_, ⟨⟨t₁, r₁'⟩, ⟨ht₁, hr₁'⟩, rfl⟩, rfl⟩
      ⟨⟨t₂, r₂'⟩, ⟨ht₂, hr₂'⟩, hz2⟩
    have hd1 : dist (g • fermiCoord m (t₁, r₁')) (g • geodesicLine m t₁) = |r₁'| := by
      rw [Subgroup.smul_def, Subgroup.smul_def, (isometry_smul ℍ (g : PSL(2, ℝ))).dist_eq,
        dist_fermiCoord_geodesicLine_self]
    have hd2 : dist (fermiCoord m (t₂, r₂')) (geodesicLine m t₂) = |r₂'| :=
      dist_fermiCoord_geodesicLine_self m t₂ r₂'
    have hmem : g • geodesicLine m t₁ ∈ ⋃ (h : G) (_ : h ≠ 1), h • mhat :=
      Set.mem_iUnion₂.mpr ⟨g, hg, ⟨geodesicLine m t₁, hmmid_sub_mhat ⟨t₁, ht₁, rfl⟩, rfl⟩⟩
    have hsep := hr₃_le (geodesicLine m t₂) ⟨t₂, ht₂, rfl⟩ (g • geodesicLine m t₁) hmem
    have htri := dist_triangle (geodesicLine m t₂) (fermiCoord m (t₂, r₂')) (g • geodesicLine m t₁)
    rw [dist_comm (geodesicLine m t₂) (fermiCoord m (t₂, r₂')), hd2,
      show fermiCoord m (t₂, r₂') = g • fermiCoord m (t₁, r₁') from hz2, hd1] at htri
    have habs1 : |r₁'| ≤ ε := abs_le.mpr hr₁'
    have habs2 : |r₂'| ≤ ε := abs_le.mpr hr₂'
    linarith [min_le_right (min (ε₀ / 2) (η / 4)) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 3))),
      min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 3)), min_le_right (r₂ / 2) (r₃ / 3)]
  · intro g hg
    rw [Set.disjoint_left]; rintro _ ⟨⟨t, r⟩, ⟨ht, hr⟩, rfl⟩ hzg
    have hmem : fermiCoord m (t, r) ∈ ⋃ (h : G) (_ : h ≠ 1), h • mhat :=
      Set.mem_iUnion₂.mpr ⟨g, hg, hzg⟩
    have hsep := hr₃_le (geodesicLine m t) ⟨t, ht, rfl⟩ (fermiCoord m (t, r)) hmem
    rw [dist_comm, dist_fermiCoord_geodesicLine_self] at hsep
    have habs : |r| ≤ ε := abs_le.mpr hr
    linarith [min_le_right (min (ε₀ / 2) (η / 4)) (min (r₁ / 2) (min (r₂ / 2) (r₃ / 3))),
      min_le_right (r₁ / 2) (min (r₂ / 2) (r₃ / 3)), min_le_right (r₂ / 2) (r₃ / 3)]

end SeamGeometry

/-! ### 3. Vertex-Avoiding Transverse Polygonal Paths -/

section VertexTransversePolygonal

/-- Refines `TauCeti.exists_simple_polygonalPath_transverse` so that no vertex of the resulting
simple polygonal path lies on any segment `s ∈ L`. -/
theorem exists_simple_polygonalPath_transverse_vertices {U : Set ℂ} (hU : IsOpen U)
    (hUconn : IsConnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (L : Finset (ℂ × ℂ)) (hL_nondeg : ∀ s ∈ L, s.1 ≠ s.2)
    (haL : ∀ s ∈ L, a ∉ segment ℝ s.1 s.2) (hbL : ∀ s ∈ L, b ∉ segment ℝ s.1 s.2) :
    ∃ Q : TauCeti.PolygonalPath, Q.IsSimple ∧ Q.start = a ∧ Q.finish = b ∧ Q.trace ⊆ U ∧
      (∀ s ∈ L, s.1 ∉ Q.trace ∧ s.2 ∉ Q.trace) ∧
      (∀ s ∈ L, ∀ i : Fin Q.numSegments,
        TauCeti.cross2 (Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) -
          Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i))) (s.2 - s.1) ≠ 0) ∧
      (∀ s ∈ L, (Q.trace ∩ segment ℝ s.1 s.2).Finite) ∧
      (∀ s ∈ L, ∀ k : Fin Q.pts.length, Q.pts[k] ∉ segment ℝ s.1 s.2) := by
  classical
  obtain ⟨P₀, hP₀s, hP₀0, hP₀1, hP₀tr, -, hP₀_end, hP₀_cr, -, -⟩ :=
    TauCeti.PolygonalPath.exists_simple_polygonalPath_transverse hU hUconn ha hb hab
      ∅ (by simp) (by simp) L haL hbL
  have hpert : ∀ n : ℕ, ∀ P : TauCeti.PolygonalPath,
      (Finset.univ.filter fun k : Fin P.pts.length ↦
        ∃ s ∈ L, P.pts[k] ∈ segment ℝ s.1 s.2).card ≤ n →
      P.IsSimple → P.start = a → P.finish = b → P.trace ⊆ U →
      (∀ s ∈ L, s.1 ∉ P.trace ∧ s.2 ∉ P.trace) →
      (∀ s ∈ L, ∀ i : Fin P.numSegments,
        TauCeti.cross2 (P.pts[i.1 + 1]'(P.lt_pts_length_succ i) -
          P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i))) (s.2 - s.1) ≠ 0) →
      ∃ Q : TauCeti.PolygonalPath, Q.IsSimple ∧ Q.start = a ∧ Q.finish = b ∧ Q.trace ⊆ U ∧
        (∀ s ∈ L, s.1 ∉ Q.trace ∧ s.2 ∉ Q.trace) ∧
        (∀ s ∈ L, ∀ i : Fin Q.numSegments,
          TauCeti.cross2 (Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) -
            Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i))) (s.2 - s.1) ≠ 0) ∧
        (∀ s ∈ L, (Q.trace ∩ segment ℝ s.1 s.2).Finite) ∧
        (∀ s ∈ L, ∀ k : Fin Q.pts.length, Q.pts[k] ∉ segment ℝ s.1 s.2) := by
    intro n
    induction n with
    | zero =>
      intro P hcard hPs hP0 hP1 hPtr hPend hPcr
      have hno : ∀ s ∈ L, ∀ k : Fin P.pts.length, P.pts[k] ∉ segment ℝ s.1 s.2 := by
        intro s hs k hmem
        have hne : (Finset.univ.filter fun j : Fin P.pts.length ↦
            ∃ s' ∈ L, P.pts[j] ∈ segment ℝ s'.1 s'.2).Nonempty :=
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, hmem⟩⟩
        have := Finset.card_pos.mpr hne; omega
      refine ⟨P, hPs, hP0, hP1, hPtr, hPend, hPcr, fun s hs ↦ ?_, hno⟩
      rw [P.trace_def, Set.iUnion_inter]
      exact Set.finite_iUnion fun i ↦ by
        rw [P.seg_def i]
        exact (TauCeti.subsingleton_segment_inter_of_cross2_ne_zero (hPcr s hs i)).finite
    | succ n ih =>
      intro P hcard hPs hP0 hP1 hPtr hPend hPcr
      obtain ⟨hPs_ne, hPs_adj, hPs_non⟩ := P.isSimple_iff.mp hPs
      set badSet := Finset.univ.filter fun k : Fin P.pts.length ↦
        ∃ s ∈ L, P.pts[k] ∈ segment ℝ s.1 s.2
      by_cases hemp : badSet = ∅
      · refine ih P (by change badSet.card ≤ n; rw [hemp]; simp) hPs hP0 hP1 hPtr hPend hPcr
      · obtain ⟨k, hk⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hk0 : 0 < k.1 := by
          by_contra h0; push Not at h0
          have hk_eq : k.1 = 0 := by omega
          obtain ⟨s, hs, hmem⟩ := (Finset.mem_filter.mp hk).2
          have hka : P.pts[k] = a := by
            have h1 : P.pts[k.1]'k.2 = P.pts[0]'(by have := P.two_le_length; omega) := by
              congr 1
            exact h1.trans hP0
          exact haL s hs (hka ▸ hmem)
        have hklast : k.1 + 1 < P.pts.length := by
          by_contra h1; push Not at h1
          have hk_eq : k.1 = P.pts.length - 1 := by omega
          obtain ⟨s, hs, hmem⟩ := (Finset.mem_filter.mp hk).2
          have hkb : P.pts[k] = b := by
            have h1 : P.pts[k.1]'k.2 = P.pts[P.pts.length - 1]'(by
                have := P.two_le_length; omega) := by congr 1
            exact h1.trans hP1
          exact hbL s hs (hkb ▸ hmem)
        set v_k := P.pts[k]
        set v_prev := P.pts[k.1 - 1]'(by omega)
        set v_next := P.pts[k.1 + 1]'hklast
        have hprev_ne : v_prev ≠ v_k := by
          have := hPs_ne ⟨k.1 - 1, by change k.1 - 1 < P.pts.length - 1; omega⟩
          simpa [v_prev, v_k, Nat.sub_add_cancel hk0] using this
        obtain ⟨rU, hrU, hbU⟩ := P.isCompact_trace.exists_thickening_subset_open hU hPtr
        let nonAdj : Finset (Fin P.numSegments × Fin P.numSegments) :=
          Finset.univ.filter fun ij ↦ ij.1.1 + 1 < ij.2.1
        have hseg_cpt : ∀ i : Fin P.numSegments, IsCompact (P.seg i) := fun i ↦ by
          rw [P.seg_def, ← TauCeti.range_segmentPath]
          exact isCompact_range (TauCeti.complexSegmentPath _ _).continuous
        have hgap_ex : ∀ ij ∈ nonAdj, ∃ d > (0 : ℝ), ∀ x ∈ P.seg ij.1, ∀ y ∈ P.seg ij.2,
            2 * d ≤ dist x y := by
          intro ij hij
          obtain ⟨d, hd, hle⟩ := exists_pos_le_dist_compact_closed
            (hseg_cpt ij.1) (hseg_cpt ij.2).isClosed
            (hPs_non ij.1 ij.2 (Finset.mem_filter.mp hij).2)
          exact ⟨d / 2, half_pos hd, fun x hx y hy ↦ by linarith [hle x hx y hy]⟩
        choose gap hgap_pos hgap_le using hgap_ex
        let endPts : Finset ℂ := L.image Prod.fst ∪ L.image Prod.snd
        have hend_ex : ∀ p ∈ endPts, ∃ d > (0 : ℝ), ∀ x ∈ P.trace, d ≤ dist x p := by
          intro p hp
          have hp_not : p ∉ P.trace := by
            rcases Finset.mem_union.mp hp with h1 | h2
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1; exact (hPend s hs).1
            · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2; exact (hPend s hs).2
          obtain ⟨d, hd, hle⟩ := exists_pos_le_dist_compact_closed P.isCompact_trace
            isClosed_singleton (Set.disjoint_singleton_right.mpr hp_not)
          exact ⟨d, hd, fun x hx ↦ hle x hx p rfl⟩
        choose egap hegap_pos hegap_le using hend_ex
        let rads : Finset ℝ := insert rU
          ((nonAdj.attach.image fun p ↦ gap p.1 p.2) ∪
           (endPts.attach.image fun p ↦ egap p.1 p.2))
        have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
        set δ := rads.min' hrads_ne
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_min'_iff]; intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact hrU
          · rcases Finset.mem_union.mp hr' with h1 | h2
            · obtain ⟨⟨ij, hij⟩, -, rfl⟩ := Finset.mem_image.mp h1; exact hgap_pos ij hij
            · obtain ⟨⟨p, hp⟩, -, rfl⟩ := Finset.mem_image.mp h2; exact hegap_pos p hp
        have hδ_U : δ ≤ rU := Finset.min'_le rads rU (Finset.mem_insert_self _ _)
        let L1 : Finset (ℂ × ℂ) := L.image fun s ↦ (s.1, s.2 - s.1)
        let L2 : Finset (ℂ × ℂ) := L.image fun s ↦ (v_prev, s.2 - s.1)
        let L3 : Finset (ℂ × ℂ) := L.image fun s ↦ (v_next, s.2 - s.1)
        let L4 : Finset (ℂ × ℂ) := {(v_prev, 1), (v_next, 1)}
        let L5 : Finset (ℂ × ℂ) :=
          if h1 : 1 < k.1 then {(v_prev, v_prev - P.pts[k.1 - 2]'(by omega))} else ∅
        let L6 : Finset (ℂ × ℂ) :=
          if h2 : k.1 + 2 < P.pts.length then {(v_next, P.pts[k.1 + 2]'h2 - v_next)} else ∅
        let L7 : Finset (ℂ × ℂ) :=
          if hne : v_next ≠ v_prev then {(v_prev, v_next - v_prev)} else ∅
        let badLines : Finset (ℂ × ℂ) := (((((L1 ∪ L2) ∪ L3) ∪ L4) ∪ L5) ∪ L6) ∪ L7
        have hbl_ne : ∀ l ∈ badLines, l.2 ≠ 0 := by
          intro l hl
          rcases Finset.mem_union.mp hl with hl6 | h7
          · rcases Finset.mem_union.mp hl6 with hl5 | h6
            · rcases Finset.mem_union.mp hl5 with hl4 | h5
              · rcases Finset.mem_union.mp hl4 with hl3 | h4
                · rcases Finset.mem_union.mp hl3 with hl2 | h3
                  · rcases Finset.mem_union.mp hl2 with h1 | h2
                    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h1
                      exact sub_ne_zero.mpr (hL_nondeg s hs).symm
                    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h2
                      exact sub_ne_zero.mpr (hL_nondeg s hs).symm
                  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h3
                    exact sub_ne_zero.mpr (hL_nondeg s hs).symm
                · rcases Finset.mem_insert.mp h4 with rfl | h4'
                  · exact one_ne_zero
                  · rw [Finset.mem_singleton] at h4'; subst h4'; exact one_ne_zero
              · dsimp only [L5] at h5; split_ifs at h5 with h1
                · rw [Finset.mem_singleton] at h5; subst h5
                  have := hPs_ne ⟨k.1 - 2, by change k.1 - 2 < P.pts.length - 1; omega⟩
                  exact sub_ne_zero.mpr (by
                    have heq : k.1 - 2 + 1 = k.1 - 1 := by omega
                    simpa [v_prev, heq] using this.symm)
                · exact (Finset.notMem_empty _ h5).elim
            · dsimp only [L6] at h6; split_ifs at h6 with h2
              · rw [Finset.mem_singleton] at h6; subst h6
                have := hPs_ne ⟨k.1 + 1, by change k.1 + 1 < P.pts.length - 1; omega⟩
                exact sub_ne_zero.mpr (by simpa [v_next] using this.symm)
              · exact (Finset.notMem_empty _ h6).elim
          · dsimp only [L7] at h7; split_ifs at h7 with hne
            · rw [Finset.mem_singleton] at h7; subst h7; exact sub_ne_zero.mpr hne
            · exact (Finset.notMem_empty _ h7).elim
        obtain ⟨z, hz_ball, hz_avoid⟩ :=
          TauCeti.exists_mem_ball_notMem_finset_lines v_k hδ_pos badLines hbl_ne
        have havoid1 : ∀ l ∈ L1, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hl))))))
        have havoid2 : ∀ l ∈ L2, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hl))))))
        have havoid3 : ∀ l ∈ L3, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))))
        have havoid4 : ∀ l ∈ L4, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hl))))
        have havoid5 : ∀ l ∈ L5, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ hl)))
        have havoid6 : ∀ l ∈ L6, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_left _ (Finset.mem_union_right _ hl))
        have havoid7 : ∀ l ∈ L7, TauCeti.cross2 (z - l.1) l.2 ≠ 0 := fun l hl ↦
          hz_avoid l (Finset.mem_union_right _ hl)
        let Q : TauCeti.PolygonalPath :=
          { pts := P.pts.set k.1 z
            two_le_length := by rw [List.length_set]; exact P.two_le_length }
        have hQ_len : Q.pts.length = P.pts.length := List.length_set
        have hQ_num : Q.numSegments = P.numSegments := congrArg (· - 1) hQ_len
        have hQ_get_ne : ∀ (j : ℕ) (hj : j < Q.pts.length), j ≠ k.1 →
            Q.pts[j]'hj = P.pts[j]'(hQ_len ▸ hj) := fun j hj hne ↦
          List.getElem_set_ne (by omega) _
        have hQ_get_eq : ∀ (hkQ : k.1 < Q.pts.length), Q.pts[k.1]'hkQ = z := fun hkQ ↦
          List.getElem_set_self (by omega)
        have hQ_close : ∀ (i : Fin Q.numSegments), ∀ y ∈ Q.seg i,
            ∃ x ∈ P.seg ⟨i.1, hQ_num ▸ i.2⟩, dist y x < δ := by
          intro i y hy
          rw [Q.seg_def, segment_eq_image] at hy
          obtain ⟨t, ht, rfl⟩ := hy
          set p0 := P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ ⟨i.1, hQ_num ▸ i.2⟩))
          set p1 := P.pts[i.1 + 1]'(P.lt_pts_length_succ ⟨i.1, hQ_num ▸ i.2⟩)
          set q0 := Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i))
          set q1 := Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i)
          have hd0 : ‖q0 - p0‖ < δ := by
            by_cases h : i.1 = k.1
            · have hq : q0 = z := by dsimp [q0]; simp only [h]; exact hQ_get_eq _
              have hp : p0 = v_k := by dsimp [p0, v_k]; congr 1
              simpa [hp, hq, Complex.dist_eq] using mem_ball.mp hz_ball
            · have : q0 = p0 := hQ_get_ne i.1 _ h
              simpa [this] using hδ_pos
          have hd1 : ‖q1 - p1‖ < δ := by
            by_cases h : i.1 + 1 = k.1
            · have hq : q1 = z := by dsimp [q1]; simp only [h]; exact hQ_get_eq _
              have hp : p1 = v_k := by dsimp [p1, v_k]; congr 1
              simpa [hp, hq, Complex.dist_eq] using mem_ball.mp hz_ball
            · have : q1 = p1 := hQ_get_ne (i.1 + 1) _ h
              simpa [this] using hδ_pos
          refine ⟨(1 - t) • p0 + t • p1, ?_, ?_⟩
          · rw [P.seg_def]; exact ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
          · rw [Complex.dist_eq, show ((1 - t) • q0 + t • q1) - ((1 - t) • p0 + t • p1) =
              (1 - t) • (q0 - p0) + t • (q1 - p1) by simp only [Complex.real_smul]; push_cast; ring]
            have htri := norm_add_le ((1 - t) • (q0 - p0)) (t • (q1 - p1))
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1] at htri
            rcases eq_or_lt_of_le ht.1 with rfl | htpos
            · linarith
            · linarith [add_lt_add_of_le_of_lt
                (mul_le_mul_of_nonneg_left hd0.le (sub_nonneg.mpr ht.2))
                (mul_lt_mul_of_pos_left hd1 htpos)]
        have hz_ne_prev : z ≠ v_prev := fun h ↦ by
          have := havoid4 (v_prev, 1) (Finset.mem_insert_self _ _)
          rw [h, sub_self, TauCeti.cross2_apply] at this; simp at this
        have hz_ne_next : z ≠ v_next := fun h ↦ by
          have := havoid4 (v_next, 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          rw [h, sub_self, TauCeti.cross2_apply] at this; simp at this
        have hQ_simp : Q.IsSimple := by
          rw [Q.isSimple_iff]
          refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
          · by_cases h1 : i.1 = k.1
            · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = z := by
                simp only [h1]; exact hQ_get_eq _
              have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = v_next := by
                rw [hQ_get_ne (i.1 + 1) _ (by omega)]; dsimp [v_next]; congr 1; omega
              rw [hq0, hq1]; exact hz_ne_next
            · by_cases h2 : i.1 + 1 = k.1
              · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = v_prev := by
                  rw [hQ_get_ne i.1 _ h1]; dsimp [v_prev]; congr 1; omega
                have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = z := by
                  simp only [h2]; exact hQ_get_eq _
                rw [hq0, hq1]; exact hz_ne_prev.symm
              · rw [hQ_get_ne i.1 _ h1, hQ_get_ne (i.1 + 1) _ h2]
                exact hPs_ne ⟨i.1, hQ_num ▸ i.2⟩
          · by_cases h1 : i.1 + 1 = k.1
            · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = v_prev := by
                rw [hQ_get_ne i.1 _ (by omega)]; dsimp [v_prev]; congr 1; omega
              have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = z := by
                simp only [h1]; exact hQ_get_eq _
              have hq1' : Q.pts[j.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ j)) = z := by
                simp only [← hij, h1]; exact hQ_get_eq _
              have hq2 : Q.pts[j.1 + 1]'(Q.lt_pts_length_succ j) = v_next := by
                rw [hQ_get_ne (j.1 + 1) _ (by omega)]; dsimp [v_next]; congr 1; omega
              rw [Q.seg_def, Q.seg_def, hq0, hq1, hq1', hq2]
              have hpn_ne : v_next ≠ v_prev := fun hEq ↦ by
                have := hPs_adj ⟨k.1 - 1, by change k.1 - 1 < P.pts.length - 1; omega⟩
                  ⟨k.1, by change k.1 < P.pts.length - 1; omega⟩ (by dsimp; omega)
                have hmem : v_prev ∈ P.seg ⟨k.1 - 1, by change k.1 - 1 < P.pts.length - 1; omega⟩ ∩
                    P.seg ⟨k.1, by change k.1 < P.pts.length - 1; omega⟩ := by
                  refine ⟨?_, ?_⟩
                  · rw [P.seg_def]; exact left_mem_segment ℝ _ _
                  · rw [P.seg_def, hEq.symm]; exact right_mem_segment ℝ _ _
                rw [this] at hmem
                have hvk_eq : P.pts[k.1]'k.2 = v_k := rfl
                exact hprev_ne (hmem.trans hvk_eq)
              have hcr := havoid7 (v_prev, v_next - v_prev)
                (by dsimp only [L7]; rw [dite_eq_left hpn_ne]; exact Finset.mem_singleton_self _)
              refine TauCeti.segment_inter_segment_eq_singleton_of_cross2_ne_zero ?_
              rwa [show TauCeti.cross2 (z - v_prev) (v_next - z) =
                TauCeti.cross2 (z - v_prev) (v_next - v_prev) by
                  simp [TauCeti.cross2_apply]; ring]
            · by_cases h2 : i.1 + 2 = k.1
              · have h1k : 1 < k.1 := by omega
                have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) =
                    P.pts[k.1 - 2]'(by omega) := by
                  rw [hQ_get_ne i.1 _ (by omega)]; congr 1; omega
                have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = v_prev := by
                  rw [hQ_get_ne (i.1 + 1) _ (by omega)]; dsimp [v_prev]; congr 1; omega
                have hq1' : Q.pts[j.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ j)) = v_prev := by
                  rw [hQ_get_ne j.1 _ (by omega)]; dsimp [v_prev]; congr 1; omega
                have hq2 : Q.pts[j.1 + 1]'(Q.lt_pts_length_succ j) = z := by
                  have : j.1 + 1 = k.1 := by omega
                  simp only [this]; exact hQ_get_eq _
                rw [Q.seg_def, Q.seg_def, hq0, hq1, hq1', hq2]
                have hcr := havoid5 (v_prev, v_prev - P.pts[k.1 - 2]'(by omega))
                  (by simp only [L5, h1k, ↓reduceDIte, Finset.mem_singleton])
                refine TauCeti.segment_inter_segment_eq_singleton_of_cross2_ne_zero ?_
                rw [TauCeti.cross2_swap]; exact neg_ne_zero.mpr hcr
              · by_cases h3 : i.1 = k.1
                · have h2k : k.1 + 2 < P.pts.length := by
                    have := Q.lt_pts_length_succ j; omega
                  have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = z := by
                    simp only [h3]; exact hQ_get_eq _
                  have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = v_next := by
                    rw [hQ_get_ne (i.1 + 1) _ (by omega)]; dsimp [v_next]; congr 1; omega
                  have hq1' : Q.pts[j.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ j)) = v_next := by
                    rw [hQ_get_ne j.1 _ (by omega)]; dsimp [v_next]; congr 1; omega
                  have hq2 : Q.pts[j.1 + 1]'(Q.lt_pts_length_succ j) = P.pts[k.1 + 2]'h2k := by
                    rw [hQ_get_ne (j.1 + 1) _ (by omega)]; congr 1; omega
                  rw [Q.seg_def, Q.seg_def, hq0, hq1, hq1', hq2]
                  have hcr := havoid6 (v_next, P.pts[k.1 + 2]'h2k - v_next)
                    (by simp only [L6, h2k, ↓reduceDIte, Finset.mem_singleton])
                  refine TauCeti.segment_inter_segment_eq_singleton_of_cross2_ne_zero ?_
                  rwa [show TauCeti.cross2 (v_next - z) (P.pts[k.1 + 2]'h2k - v_next) =
                    -TauCeti.cross2 (z - v_next) (P.pts[k.1 + 2]'h2k - v_next) by
                      simp [TauCeti.cross2_apply]; ring, neg_ne_zero]
                · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) =
                      P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ ⟨i.1, hQ_num ▸ i.2⟩)) :=
                    hQ_get_ne i.1 _ h3
                  have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) =
                      P.pts[i.1 + 1]'(P.lt_pts_length_succ ⟨i.1, hQ_num ▸ i.2⟩) :=
                    hQ_get_ne (i.1 + 1) _ h1
                  have hq1' : Q.pts[j.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ j)) =
                      P.pts[j.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ ⟨j.1, hQ_num ▸ j.2⟩)) :=
                    hQ_get_ne j.1 _ (by omega)
                  have hq2 : Q.pts[j.1 + 1]'(Q.lt_pts_length_succ j) =
                      P.pts[j.1 + 1]'(P.lt_pts_length_succ ⟨j.1, hQ_num ▸ j.2⟩) :=
                    hQ_get_ne (j.1 + 1) _ (by omega)
                  rw [Q.seg_def, Q.seg_def, hq0, hq1, hq1', hq2]
                  have := hPs_adj ⟨i.1, hQ_num ▸ i.2⟩ ⟨j.1, hQ_num ▸ j.2⟩ hij
                  rw [P.seg_def, P.seg_def] at this
                  exact this
          · rw [Set.disjoint_left]; intro y hyi hyj
            obtain ⟨x₁, hx₁, hd₁⟩ := hQ_close i y hyi
            obtain ⟨x₂, hx₂, hd₂⟩ := hQ_close j y hyj
            let pair : Fin P.numSegments × Fin P.numSegments :=
              (⟨i.1, hQ_num ▸ i.2⟩, ⟨j.1, hQ_num ▸ j.2⟩)
            have hpair : pair ∈ nonAdj := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
            have hδ_gap : δ ≤ gap pair hpair := Finset.min'_le rads _
              (Finset.mem_insert_of_mem (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨⟨pair, hpair⟩, Finset.mem_attach _ _, rfl⟩)))
            have hsep := hgap_le pair hpair x₁ hx₁ x₂ hx₂
            have htri := dist_triangle x₁ y x₂; rw [dist_comm x₁ y] at htri; linarith
        have hQ_start : Q.start = a := by
          change Q.pts[0]'_ = a
          rw [hQ_get_ne 0 _ (by omega)]; exact hP0
        have hQ_finish : Q.finish = b := by
          change Q.pts[Q.pts.length - 1]'_ = b
          have h1 : Q.pts[Q.pts.length - 1]'(by have := Q.two_le_length; omega) =
              Q.pts[P.pts.length - 1]'(by rw [hQ_len]; have := P.two_le_length; omega) := by
            congr 1
          rw [h1, hQ_get_ne (P.pts.length - 1) _ (by omega)]; exact hP1
        have hQ_tr : Q.trace ⊆ U := fun y hy ↦ by
          rw [Q.trace_def, mem_iUnion] at hy; obtain ⟨i, hyi⟩ := hy
          obtain ⟨x, hx, hd⟩ := hQ_close i y hyi
          exact hbU (mem_thickening_iff.mpr ⟨x,
            P.trace_def ▸ mem_iUnion.mpr ⟨⟨i.1, hQ_num ▸ i.2⟩, hx⟩, lt_of_lt_of_le hd hδ_U⟩)
        have hQ_end : ∀ s ∈ L, s.1 ∉ Q.trace ∧ s.2 ∉ Q.trace := by
          intro s hs
          have hno_p : ∀ p ∈ endPts, p ∉ Q.trace := fun p hp hptr ↦ by
            rw [Q.trace_def, mem_iUnion] at hptr; obtain ⟨i, hpi⟩ := hptr
            obtain ⟨x, hx, hd⟩ := hQ_close i p hpi
            have hδ_e : δ ≤ egap p hp := Finset.min'_le rads _
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩)))
            have := hegap_le p hp x (P.trace_def ▸ mem_iUnion.mpr ⟨⟨i.1, hQ_num ▸ i.2⟩, hx⟩)
            rw [dist_comm] at this; linarith
          exact ⟨hno_p s.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩)),
            hno_p s.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, hs, rfl⟩))⟩
        have hQ_cr : ∀ s ∈ L, ∀ i : Fin Q.numSegments,
            TauCeti.cross2 (Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) -
              Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i))) (s.2 - s.1) ≠ 0 := by
          intro s hs i
          by_cases h1 : i.1 = k.1
          · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = z := by
              simp only [h1]; exact hQ_get_eq _
            have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = v_next := by
              rw [hQ_get_ne (i.1 + 1) _ (by omega)]; dsimp [v_next]; congr 1; omega
            rw [hq0, hq1, show TauCeti.cross2 (v_next - z) (s.2 - s.1) =
              -TauCeti.cross2 (z - v_next) (s.2 - s.1) by simp [TauCeti.cross2_apply]; ring,
              neg_ne_zero]
            exact havoid3 (v_next, s.2 - s.1) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
          · by_cases h2 : i.1 + 1 = k.1
            · have hq0 : Q.pts[i.1]'(Nat.lt_of_succ_lt (Q.lt_pts_length_succ i)) = v_prev := by
                rw [hQ_get_ne i.1 _ h1]; dsimp [v_prev]; congr 1; omega
              have hq1 : Q.pts[i.1 + 1]'(Q.lt_pts_length_succ i) = z := by
                simp only [h2]; exact hQ_get_eq _
              rw [hq0, hq1]
              exact havoid2 (v_prev, s.2 - s.1) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
            · rw [hQ_get_ne i.1 _ h1, hQ_get_ne (i.1 + 1) _ h2]
              exact hPcr s hs ⟨i.1, hQ_num ▸ i.2⟩
        have hz_not_L : ∀ s ∈ L, z ∉ segment ℝ s.1 s.2 := fun s hs hmem ↦ by
          have hcr := havoid1 (s.1, s.2 - s.1) (Finset.mem_image.mpr ⟨s, hs, rfl⟩)
          obtain ⟨t, -, rfl⟩ := segment_eq_image' ℝ s.1 s.2 ▸ hmem
          rw [add_sub_cancel_left] at hcr
          exact hcr (by simp [TauCeti.cross2_apply]; ring)
        have hcard' : (Finset.univ.filter fun j : Fin Q.pts.length ↦
            ∃ s ∈ L, Q.pts[j] ∈ segment ℝ s.1 s.2).card ≤ n := by
          let badQ := Finset.univ.filter fun j : Fin Q.pts.length ↦
            ∃ s ∈ L, Q.pts[j] ∈ segment ℝ s.1 s.2
          let emb : Fin Q.pts.length ↪ Fin P.pts.length :=
            ⟨fun j ↦ ⟨j.1, hQ_len ▸ j.2⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : badQ.map emb ⊆ badSet.erase k := by
            intro j hj
            obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
            obtain ⟨s, hs, hmem⟩ := (Finset.mem_filter.mp hj').2
            have hne : j'.1 ≠ k.1 := fun hEq ↦ by
              have hzj : Q.pts[j'.1]'j'.2 = z := by simp only [hEq]; exact hQ_get_eq _
              exact hz_not_L s hs (hzj ▸ hmem)
            refine Finset.mem_erase.mpr ⟨fun hEq ↦ hne (congrArg Fin.val hEq),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs, ?_⟩⟩
            change P.pts[j'.1]'(hQ_len ▸ j'.2) ∈ segment ℝ s.1 s.2
            rwa [← hQ_get_ne j'.1 j'.2 hne]
          have hlt := (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hk)
          rw [Finset.card_map] at hlt; change badQ.card ≤ n; omega
        exact ih Q hcard' hQ_simp hQ_start hQ_finish hQ_tr hQ_end hQ_cr
  exact hpert _ P₀ le_rfl hP₀s hP₀0 hP₀1 hP₀tr hP₀_end (fun s hs ↦ hP₀_cr s hs (hL_nondeg s hs))

end VertexTransversePolygonal

end TauCeti.UpperHalfPlane

end
