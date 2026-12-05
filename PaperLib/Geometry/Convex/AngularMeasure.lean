module

public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Polygon.InteriorSector
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import PaperLib.Geometry.Polygon.EarClipping
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Map
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Brass Angular Measures, Boundary Arcs, and Fankhänel $B$-Measures

Minkowski-gauge radial projections onto convex boundaries, counterclockwise and short boundary
arcs, Brass angular measures, Brass's simple-polygon angle-sum and sector-subdivision theorems,
and Fankhänel $B$-measures and $B$-domains over `Mathlib`, `TauCeti`, and `PaperLib`.

## Main declarations

- `ConvexBody.radialProj`, `ConvexBody.radialProjSphereHomeomorph`: gauge radial projection and
  unit-sphere homeomorphism onto $\partial K$.
- `ConvexBody.openCCWArc`, `ConvexBody.closedCCWArc`, `ConvexBody.shortArc`: counterclockwise and
  convex-cone short boundary arcs on $\partial K$.
- `ConvexBody.IsAngularMeasure`, `ConvexBody.angularMeasureCCW`, `ConvexBody.angularMeasureAngle`:
  Brass angular measures and induced oriented/unoriented angles.
- `ConvexBody.sum_angularMeasureCCW_polygon_eq`, `ConvexBody.sum_angularMeasureCCW_chain_eq`,
  `ConvexBody.mul_le_angularMeasureCCW_of_chain`, `ConvexBody.mul_le_angularMeasureCCW_of_finset`,
  `ConvexBody.card_mul_le_two_pi_of_pairwise_angularMeasureCCW`: angle sums and subdivisions.
- `ConvexBody.IsBMeasure`, `ConvexBody.IsBDomain`,
  `ConvexBody.pi_div_two_le_angularMeasureCCW_of_inner_outerNormal_nonpos`,
  `ConvexBody.pi_div_two_le_angularMeasureCCW_swap_of_inner_outerNormal_nonpos`,
  `ConvexBody.pi_div_two_le_angularMeasureAngle_of_inner_outerNormal_nonpos`,
  `ConvexBody.card_le_four_of_pairwise_inner_outerNormal_nonpos`: $B$-measures and $B$-domains.
- `ConvexBody.radialEuclideanAngularMeasure`, `ConvexBody.isBMeasure_unitDisk`,
  `ConvexBody.isBDomain_unitDisk`, and negative witnesses.
-/

public section

open Filter MeasureTheory Set
open scoped Pointwise Real RealInnerProductSpace Topology

namespace ConvexBody

/-! ### Private Helpers -/

private noncomputable abbrev toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

private lemma toC_ne_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) : toC u ≠ 0 :=
  (map_ne_zero_iff toC toC.injective).mpr hu

private lemma measure_union_eq_of_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm ((measure_union_le s t).trans (by rw [ht, add_zero])) (measure_mono subset_union_left)

private lemma measure_pair_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α} {a b : α}
    (ha : μ {a} = 0) (hb : μ {b} = 0) : μ {a, b} = 0 := by
  rw [Set.insert_eq]
  exact nonpos_iff_eq_zero.mp ((measure_union_le {a} {b}).trans (by rw [ha, hb, add_zero]))

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E]
    (x : Metric.sphere (0 : E) 1) : (x : E) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.2]; exact one_ne_zero)

private lemma ccwAngle_eq_add_of_add_lt_two_pi {u w z : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (hz : z ≠ 0)
    (hlt : Polygon.ccwAngle u w + Polygon.ccwAngle w z < 2 * π) :
    Polygon.ccwAngle u z = Polygon.ccwAngle u w + Polygon.ccwAngle w z := by
  by_cases hle : Polygon.ccwAngle u w ≤ Polygon.ccwAngle u z
  · exact (Polygon.ccwAngle_add_ccwAngle hu hz hw hle).symm
  · exfalso; have h1 := Polygon.ccwAngle_add_ccwAngle hu hw hz (not_le.mp hle).le
    have hwz0 : Polygon.ccwAngle w z ≠ 0 := fun h0 ↦ by
      obtain ⟨r, hr, rfl⟩ := (Polygon.ccwAngle_eq_zero_iff hw hz).mp h0
      have hsm := Polygon.ccwAngle_smul zero_lt_one hr u w; rw [one_smul] at hsm
      linarith [not_le.mp hle]
    linarith [Polygon.ccwAngle_add_symm hw hz hwz0, Polygon.ccwAngle_nonneg u z]

private lemma ccwAngle_add_eq_of_le_right {u v w : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hle : Polygon.ccwAngle w v ≤ Polygon.ccwAngle u v) :
    Polygon.ccwAngle u w + Polygon.ccwAngle w v = Polygon.ccwAngle u v := by
  by_cases hle' : Polygon.ccwAngle u w ≤ Polygon.ccwAngle u v
  · exact Polygon.ccwAngle_add_ccwAngle hu hv hw hle'
  · exfalso; have h1 := Polygon.ccwAngle_add_ccwAngle hu hw hv (not_le.mp hle').le
    have hvw0 : Polygon.ccwAngle v w ≠ 0 := fun h0 ↦ by
      rw [h0, add_zero] at h1; linarith [not_le.mp hle']
    linarith [Polygon.ccwAngle_add_symm hv hw hvw0, Polygon.ccwAngle_lt_two_pi u w]

private lemma ccwAngle_div_left {a : ℂ} (ha : a ≠ 0) (u v : ℂ) :
    Polygon.ccwAngle (u / a) (v / a) = Polygon.ccwAngle u v := by
  rw [Polygon.ccwAngle_def, Polygon.ccwAngle_def, div_div_div_cancel_right₀ ha]

private lemma det_pos_of_im_div_pos {u v : ℂ} (h : 0 < (v / u).im) :
    0 < u.re * v.im - u.im * v.re := by
  have hu : u ≠ 0 := fun h0 ↦ by simp [h0] at h
  rw [Complex.div_im, ← sub_div] at h
  linarith [(div_pos_iff_of_pos_right (Complex.normSq_pos.mpr hu)).mp h]

private lemma exists_pos_comb_of_inOpenCCWSector {u v z : ℂ} (huv : 0 < (v / u).im)
    (hz : Polygon.InOpenCCWSector u v z) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ z = a • u + b • v := by
  have hu : u ≠ 0 := fun h ↦ by simp [h] at huv
  have hv : v ≠ 0 := fun h ↦ by simp [h] at huv
  obtain ⟨hz0, hpos_uz, hlt_uz⟩ := Polygon.inOpenCCWSector_iff.mp hz
  have huv_ioo := (Polygon.ccwAngle_mem_Ioo_pi_iff u v).mpr huv
  have hD := det_pos_of_im_div_pos huv
  have hnb := det_pos_of_im_div_pos
    ((Polygon.ccwAngle_mem_Ioo_pi_iff u z).mp ⟨hpos_uz, hlt_uz.trans huv_ioo.2⟩)
  have hzv := Polygon.ccwAngle_add_ccwAngle hu hv hz0 hlt_uz.le
  have hna := det_pos_of_im_div_pos
    ((Polygon.ccwAngle_mem_Ioo_pi_iff z v).mp ⟨by linarith, by linarith⟩)
  set D : ℝ := u.re * v.im - u.im * v.re
  refine ⟨(z.re * v.im - z.im * v.re) / D, (u.re * z.im - u.im * z.re) / D,
    div_pos hna hD, div_pos hnb hD, Complex.ext ?_ ?_⟩ <;>
  · simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    apply mul_right_cancel₀ hD.ne'
    rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hD.ne', mul_right_comm, div_mul_cancel₀ _ hD.ne']
    dsimp only [D]; ring

private lemma inner_eq_re_div_of_norm_eq_one (u w : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    ⟪u, w⟫ = (toC w / toC u).re := by
  have hu' : Complex.normSq (toC u) = 1 := by
    rw [Complex.normSq_eq_norm_sq, LinearIsometryEquiv.norm_map, hu, one_pow]
  rw [Complex.div_re, hu', div_one, div_one, ← LinearIsometryEquiv.inner_map_map toC,
    Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

private lemma measurable_ccwAngle_right (u : ℂ) : Measurable fun z : ℂ ↦ Polygon.ccwAngle u z := by
  have harg : Measurable fun z : ℂ ↦ (z / u).arg :=
    Complex.measurable_arg.comp (measurable_id.div_const u)
  simpa only [Polygon.ccwAngle_def] using
    Measurable.ite (measurableSet_le measurable_const harg) harg (harg.add_const (2 * π))

/-! ### Section 1: Boundary Radial Projection -/

section RadialProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ConvexBody E}

/-- The Minkowski-gauge *radial projection* onto $\partial K$: $v \mapsto \gamma_K(v)^{-1} v$. -/
noncomputable def radialProj (K : ConvexBody E) (v : E) : E := (gauge (K : Set E) v)⁻¹ • v

/-- Definitional unfolding of `ConvexBody.radialProj`. -/
theorem radialProj_def (K : ConvexBody E) (v : E) :
    K.radialProj v = (gauge (K : Set E) v)⁻¹ • v := (rfl)

@[simp, grind =]
theorem radialProj_zero (K : ConvexBody E) : K.radialProj 0 = 0 := by simp [radialProj_def]

/-- Every nonzero vector projects to a vector of Minkowski gauge $1$. -/
theorem gauge_radialProj (h0 : (0 : E) ∈ interior (K : Set E)) {v : E} (hv : v ≠ 0) :
    gauge (K : Set E) (K.radialProj v) = 1 := by
  have hpos := (K.gauge_pos_iff h0).mpr hv
  rw [radialProj_def, gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul,
    inv_mul_cancel₀ hpos.ne']

/-- Every nonzero vector projects onto the boundary $\partial K$. -/
theorem radialProj_mem_frontier (h0 : (0 : E) ∈ interior (K : Set E)) {v : E} (hv : v ≠ 0) :
    K.radialProj v ∈ frontier (K : Set E) :=
  (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0)).mp
    (K.gauge_radialProj h0 hv)

/-- The radial projection of a nonzero vector is nonzero. -/
theorem radialProj_ne_zero (h0 : (0 : E) ∈ interior (K : Set E)) {v : E} (hv : v ≠ 0) :
    K.radialProj v ≠ 0 := smul_ne_zero (inv_ne_zero ((K.gauge_pos_iff h0).mpr hv).ne') hv

/-- Every boundary point of $K$ is nonzero when $0 \in \mathrm{int}(K)$. -/
theorem ne_zero_of_mem_frontier (h0 : (0 : E) ∈ interior (K : Set E))
    {x : E} (hx : x ∈ frontier (K : Set E)) : x ≠ 0 := fun h ↦ hx.2 (h ▸ h0)

/-- The radial projection acts as the identity on $\partial K$. -/
theorem radialProj_eq_self (h0 : (0 : E) ∈ interior (K : Set E))
    {x : E} (hx : x ∈ frontier (K : Set E)) : K.radialProj x = x := by
  rw [radialProj_def,
    (gauge_eq_one_iff_mem_frontier K.convex (mem_interior_iff_mem_nhds.mp h0)).mpr hx,
    inv_one, one_smul]

/-- Positive scaling invariance of `ConvexBody.radialProj`. -/
theorem radialProj_smul_of_pos (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (v : E) :
    K.radialProj (r • v) = K.radialProj v := by
  rw [radialProj_def, radialProj_def, gauge_smul_of_nonneg hr.le, smul_eq_mul, mul_inv,
    smul_smul, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

/-- Central symmetry: for an origin-symmetric convex body $K$, `K.radialProj` is odd. -/
theorem radialProj_neg (hSym : K.IsOriginSymmetric) (v : E) :
    K.radialProj (-v) = -K.radialProj v := by
  have hg : gauge (K : Set E) (-v) = gauge (K : Set E) v := by
    simpa [neg_one_smul] using gauge_smul hSym.balanced (-1 : ℝ) v
  rw [radialProj_def, radialProj_def, hg, smul_neg]

/-- Two nonzero vectors have the same radial projection iff they lie on the same open ray. -/
theorem radialProj_eq_iff_exists_pos_smul (h0 : (0 : E) ∈ interior (K : Set E))
    {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) :
    K.radialProj u = K.radialProj v ↔ ∃ r : ℝ, 0 < r ∧ v = r • u := by
  refine ⟨fun heq ↦ ?_, fun ⟨r, hr, h⟩ ↦ h ▸ (K.radialProj_smul_of_pos hr u).symm⟩
  have hgu := (K.gauge_pos_iff h0).mpr hu; have hgv := (K.gauge_pos_iff h0).mpr hv
  refine ⟨gauge (K : Set E) v / gauge (K : Set E) u, div_pos hgv hgu, ?_⟩
  have h1 := congrArg (gauge (K : Set E) v • ·) heq.symm
  simp only [radialProj_def, smul_smul, mul_inv_cancel₀ hgv.ne', one_smul] at h1
  simpa only [div_eq_mul_inv] using h1

/-- `ConvexBody.radialProj` is continuous away from the origin. -/
theorem continuousOn_radialProj (h0 : (0 : E) ∈ interior (K : Set E)) :
    ContinuousOn K.radialProj ({0}ᶜ : Set E) :=
  ((continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp h0)).continuousOn.inv₀
    fun _ hv ↦ ((K.gauge_pos_iff h0).mpr hv).ne').smul continuousOn_id

/-- `ConvexBody.radialProj` is Borel measurable on any second-countable real normed space. -/
theorem measurable_radialProj [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h0 : (0 : E) ∈ interior (K : Set E)) : Measurable K.radialProj :=
  (continuous_gauge K.convex (mem_interior_iff_mem_nhds.mp h0)).measurable.inv.smul measurable_id

private lemma radialProj_inv_norm_mem_sphere (h0 : (0 : E) ∈ interior (K : Set E))
    (y : frontier (K : Set E)) : ‖(y : E)‖⁻¹ • (y : E) ∈ Metric.sphere (0 : E) 1 := by
  have hpos := norm_pos_iff.mpr (K.ne_zero_of_mem_frontier h0 y.2)
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne']

/-- Homeomorphism from the unit sphere $S(0, 1) \subseteq E$ onto $\partial K$. -/
noncomputable def radialProjSphereHomeomorph (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) : Metric.sphere (0 : E) 1 ≃ₜ frontier (K : Set E) where
  toFun x := ⟨K.radialProj x, K.radialProj_mem_frontier h0 (sphere_val_ne_zero x)⟩
  invFun y := ⟨‖(y : E)‖⁻¹ • (y : E), K.radialProj_inv_norm_mem_sphere h0 y⟩
  left_inv x := Subtype.ext <| by
    have hgpos := (K.gauge_pos_iff h0).mpr (sphere_val_ne_zero x)
    change ‖K.radialProj x‖⁻¹ • K.radialProj x = (x : E)
    rw [radialProj_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hgpos.le),
      mem_sphere_zero_iff_norm.mp x.2, mul_one, inv_inv, smul_smul, mul_inv_cancel₀ hgpos.ne',
      one_smul]
  right_inv y := Subtype.ext <| by
    have hpos := inv_pos.mpr (norm_pos_iff.mpr (K.ne_zero_of_mem_frontier h0 y.2))
    change K.radialProj (‖(y : E)‖⁻¹ • (y : E)) = (y : E)
    rw [K.radialProj_smul_of_pos hpos, K.radialProj_eq_self h0 y.2]
  continuous_toFun := ((K.continuousOn_radialProj h0).comp_continuous continuous_subtype_val
    sphere_val_ne_zero).subtype_mk _
  continuous_invFun := (((continuous_norm.comp continuous_subtype_val).inv₀ fun y ↦
    norm_ne_zero_iff.mpr (K.ne_zero_of_mem_frontier h0 y.2)).smul
      continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem radialProjSphereHomeomorph_apply (K : ConvexBody E) (h0 : (0 : E) ∈ interior (K : Set E))
    (x : Metric.sphere (0 : E) 1) :
    ((K.radialProjSphereHomeomorph h0 x : frontier (K : Set E)) : E) = K.radialProj x := (rfl)

@[simp, grind =]
theorem radialProjSphereHomeomorph_symm_apply (K : ConvexBody E)
    (h0 : (0 : E) ∈ interior (K : Set E)) (y : frontier (K : Set E)) :
    (((K.radialProjSphereHomeomorph h0).symm y : Metric.sphere (0 : E) 1) : E) =
      ‖(y : E)‖⁻¹ • (y : E) := (rfl)
end RadialProjection

/-! ### Section 2: Counterclockwise and Short Boundary Arcs -/

section BoundaryArcs

variable {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {u v w z : EuclideanSpace ℝ (Fin 2)}

private lemma neg_mem_frontier_iff (hSym : K.IsOriginSymmetric) :
    -z ∈ frontier (K : Set _) ↔ z ∈ frontier (K : Set _) := by
  have hfr : frontier (-(K : Set (EuclideanSpace ℝ (Fin 2)))) = -frontier (K : Set _) := by
    simpa only [Homeomorph.coe_neg, image_neg_eq_neg] using
      ((Homeomorph.neg (EuclideanSpace ℝ (Fin 2))).image_frontier (K : Set _)).symm
  rw [← Set.mem_neg, ← hfr, hSym.neg_coe]

/-- The *open counterclockwise boundary arc* of $K \subseteq \mathbb{R}^2$ from $u$ to $v$. -/
def openCCWArc (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) |
    Polygon.InOpenCCWSector (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) (Complex.orthonormalBasisOneI.repr.symm z)}

@[simp, grind =]
theorem mem_openCCWArc_iff : z ∈ K.openCCWArc u v ↔ z ∈ frontier (K : Set _) ∧
    Polygon.InOpenCCWSector (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) (Complex.orthonormalBasisOneI.repr.symm z) :=
  Iff.rfl

/-- Every open counterclockwise boundary arc is contained in $\partial K$. -/
theorem openCCWArc_subset_frontier : K.openCCWArc u v ⊆ frontier (K : Set _) := fun _ hz ↦ hz.1

private lemma openCCWArc_eq_empty_of_ccwAngle_eq_zero
    (h0 : Polygon.ccwAngle (toC u) (toC v) = 0) : K.openCCWArc u v = ∅ := by
  ext z; simp only [mem_openCCWArc_iff, Polygon.inOpenCCWSector_iff, mem_empty_iff_false,
    iff_false, not_and]
  intro _ _ h1 h2; change Polygon.ccwAngle (toC u) (toC z) < Polygon.ccwAngle (toC u) (toC v) at h2
  linarith

@[simp, grind =]
theorem openCCWArc_self : K.openCCWArc u u = ∅ :=
  K.openCCWArc_eq_empty_of_ccwAngle_eq_zero (Polygon.ccwAngle_self _)

/-- Every open counterclockwise boundary arc is Borel measurable. -/
theorem measurableSet_openCCWArc : MeasurableSet (K.openCCWArc u v) := by
  have heq : K.openCCWArc u v = frontier (K : Set _) ∩ ({z | toC z ≠ 0} ∩
      ({z | 0 < Polygon.ccwAngle (toC u) (toC z)} ∩
        {z | Polygon.ccwAngle (toC u) (toC z) < Polygon.ccwAngle (toC u) (toC v)})) := by
    ext z; simp [mem_openCCWArc_iff, Polygon.inOpenCCWSector_iff, toC]
  have hφ := (measurable_ccwAngle_right (toC u)).comp toC.continuous.measurable
  rw [heq]
  exact isClosed_frontier.measurableSet.inter
    ((isOpen_ne.preimage toC.continuous).measurableSet.inter
      ((measurableSet_lt measurable_const hφ).inter (measurableSet_lt hφ measurable_const)))

/-- Positive scaling invariance of `ConvexBody.openCCWArc`. -/
theorem openCCWArc_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    K.openCCWArc (r • u) (s • v) = K.openCCWArc u v := by
  ext z; simp only [mem_openCCWArc_iff, Polygon.inOpenCCWSector_iff, map_smul,
    Polygon.ccwAngle_smul hr hs]
  have h1 := Polygon.ccwAngle_smul hr zero_lt_one (toC u) (toC z); rw [one_smul] at h1
  exact and_congr_right fun _ ↦ by
    change toC z ≠ 0 ∧ 0 < Polygon.ccwAngle (r • toC u) (toC z) ∧ _ ↔ _; rw [h1]

/-- Negating an open counterclockwise boundary arc negates endpoints. -/
theorem image_neg_openCCWArc (hSym : K.IsOriginSymmetric) :
    Neg.neg '' K.openCCWArc u v = K.openCCWArc (-u) (-v) := by
  ext z; simp only [Set.mem_image, mem_openCCWArc_iff, Polygon.inOpenCCWSector_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hw_fr, hw0, h1, h2⟩, rfl⟩
    refine ⟨(neg_mem_frontier_iff hSym).mpr hw_fr, by rw [map_neg]; exact neg_ne_zero.mpr hw0,
      by rw [map_neg, map_neg, Polygon.ccwAngle_neg_neg]; exact h1, ?_⟩
    rw [map_neg, map_neg, map_neg, Polygon.ccwAngle_neg_neg, Polygon.ccwAngle_neg_neg]; exact h2
  · rintro ⟨hz_fr, hz0, h1, h2⟩
    refine ⟨-z, ⟨(neg_mem_frontier_iff hSym).mpr hz_fr, by rw [map_neg]; exact neg_ne_zero.mpr hz0,
      ?_, ?_⟩, neg_neg z⟩
    · rw [map_neg] at h1 ⊢; rwa [← Polygon.ccwAngle_neg_neg, neg_neg] at h1
    · rw [map_neg, map_neg] at h2; rw [map_neg]
      rwa [← Polygon.ccwAngle_neg_neg (toC u), ← Polygon.ccwAngle_neg_neg (toC u) (toC v), neg_neg]

/-- Right monotonicity of `ConvexBody.openCCWArc`. -/
theorem openCCWArc_mono_right
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm w) ≤
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.openCCWArc u w ⊆ K.openCCWArc u v := fun _ hz ↦
  let ⟨hz0, h1, h2⟩ := Polygon.inOpenCCWSector_iff.mp hz.2
  ⟨hz.1, Polygon.inOpenCCWSector_iff.mpr ⟨hz0, h1, h2.trans_le hle⟩⟩

/-- Left monotonicity of `ConvexBody.openCCWArc`. -/
theorem openCCWArc_mono_left (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm w)
        (Complex.orthonormalBasisOneI.repr.symm v) ≤
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.openCCWArc w v ⊆ K.openCCWArc u v := by
  have hadd := ccwAngle_add_eq_of_le_right (toC_ne_zero hu) (toC_ne_zero hv) (toC_ne_zero hw) hle
  intro z hz; obtain ⟨hz0, h1, h2⟩ := Polygon.inOpenCCWSector_iff.mp hz.2
  have heq := ccwAngle_eq_add_of_add_lt_two_pi (toC_ne_zero hu) (toC_ne_zero hw) hz0
    (by linarith [Polygon.ccwAngle_lt_two_pi (toC u) (toC v)])
  exact ⟨hz.1, Polygon.inOpenCCWSector_iff.mpr
    ⟨hz0, by linarith [Polygon.ccwAngle_nonneg (toC u) (toC w)], by linarith⟩⟩

private lemma radialProj_eq_of_ccwAngle_eq_zero
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hw : w ≠ 0) (hz_fr : z ∈ frontier (K : Set _))
    (hzero : Polygon.ccwAngle (toC w) (toC z) = 0) : z = K.radialProj w := by
  obtain ⟨r, hr, h⟩ := (Polygon.ccwAngle_eq_zero_iff (toC_ne_zero hw)
    (toC_ne_zero (K.ne_zero_of_mem_frontier h0 hz_fr))).mp hzero
  rw [← K.radialProj_eq_self h0 hz_fr, toC.injective (by rwa [map_smul] : toC z = toC (r • w)),
    K.radialProj_smul_of_pos hr]

private lemma ccwAngle_radialProj_right
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hw : w ≠ 0) :
    Polygon.ccwAngle (toC u) (toC (K.radialProj w)) = Polygon.ccwAngle (toC u) (toC w) := by
  rw [radialProj_def, map_smul]
  have h := Polygon.ccwAngle_smul zero_lt_one (inv_pos.mpr ((K.gauge_pos_iff h0).mpr hw))
    (toC u) (toC w)
  rwa [one_smul] at h

/-- **Disjoint splitting of an open counterclockwise boundary arc** by an intermediate ray $w$. -/
theorem openCCWArc_union_partition (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hpos : 0 < Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm w))
    (hlt : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm w) <
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.openCCWArc u v = K.openCCWArc u w ∪ {K.radialProj w} ∪ K.openCCWArc w v ∧
      Disjoint (K.openCCWArc u w) {K.radialProj w} ∧
      Disjoint (K.openCCWArc u w) (K.openCCWArc w v) ∧
      Disjoint ({K.radialProj w} : Set _) (K.openCCWArc w v) := by
  have hu' := toC_ne_zero hu; have hv' := toC_ne_zero hv; have hw' := toC_ne_zero hw
  have hadd_uv := Polygon.ccwAngle_add_ccwAngle hu' hv' hw' hlt.le
  have hrp := K.ccwAngle_radialProj_right h0 (u := u) hw
  have hmem : ∀ z ∈ K.openCCWArc w v, Polygon.ccwAngle (toC u) (toC z) =
      Polygon.ccwAngle (toC u) (toC w) + Polygon.ccwAngle (toC w) (toC z) := fun z hz ↦
    ccwAngle_eq_add_of_add_lt_two_pi hu' hw' (Polygon.inOpenCCWSector_iff.mp hz.2).1
      (by linarith [(Polygon.inOpenCCWSector_iff.mp hz.2).2.2,
        Polygon.ccwAngle_lt_two_pi (toC u) (toC v)])
  refine ⟨?_, Set.disjoint_singleton_right.mpr fun h ↦ by
      linarith [(Polygon.inOpenCCWSector_iff.mp h.2).2.2, hrp],
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      linarith [(Polygon.inOpenCCWSector_iff.mp h1.2).2.2,
        (Polygon.inOpenCCWSector_iff.mp h2.2).2.1, hmem z h2],
    Set.disjoint_singleton_left.mpr fun h ↦ by
      linarith [(Polygon.inOpenCCWSector_iff.mp h.2).2.1, hmem _ h, hrp]⟩
  ext z; simp only [mem_union, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨hz0, h1, h2⟩ := Polygon.inOpenCCWSector_iff.mp hz.2
    rcases lt_trichotomy (Polygon.ccwAngle (toC u) (toC z)) (Polygon.ccwAngle (toC u) (toC w)) with
      h_lt | h_eq | h_gt
    · exact Or.inl (Or.inl ⟨hz.1, Polygon.inOpenCCWSector_iff.mpr ⟨hz0, h1, h_lt⟩⟩)
    · exact Or.inl (Or.inr (K.radialProj_eq_of_ccwAngle_eq_zero h0 hw hz.1
        (by linarith [Polygon.ccwAngle_add_ccwAngle hu' hz0 hw' h_eq.ge])))
    · have := Polygon.ccwAngle_add_ccwAngle hu' hz0 hw' h_gt.le
      exact Or.inr ⟨hz.1, Polygon.inOpenCCWSector_iff.mpr ⟨hz0, by linarith, by linarith⟩⟩
  · rintro ((h | rfl) | h)
    · exact K.openCCWArc_mono_right hlt.le h
    · exact ⟨K.radialProj_mem_frontier h0 hw, Polygon.inOpenCCWSector_iff.mpr
        ⟨toC_ne_zero (K.radialProj_ne_zero h0 hw), hrp.symm ▸ hpos, hrp.symm ▸ hlt⟩⟩
    · obtain ⟨hz0, h1, h2⟩ := Polygon.inOpenCCWSector_iff.mp h.2
      exact ⟨h.1, Polygon.inOpenCCWSector_iff.mpr
        ⟨hz0, by rw [hmem z h]; linarith, by rw [hmem z h]; linarith⟩⟩

/-- **Complementary boundary partition** for non-codirectional nonzero $u, v$. -/
theorem frontier_eq_openCCWArc_union_complementary
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) ≠ 0) :
    frontier (K : Set _) =
      K.openCCWArc u v ∪ {K.radialProj u, K.radialProj v} ∪ K.openCCWArc v u ∧
      Disjoint (K.openCCWArc u v) {K.radialProj u, K.radialProj v} ∧
      Disjoint (K.openCCWArc u v) (K.openCCWArc v u) ∧
      Disjoint ({K.radialProj u, K.radialProj v} : Set _) (K.openCCWArc v u) := by
  have hu' := toC_ne_zero hu; have hv' := toC_ne_zero hv
  have hsymm := Polygon.ccwAngle_add_symm hu' hv' hne
  have hrpu : Polygon.ccwAngle (toC u) (toC (K.radialProj u)) = 0 := by
    rw [K.ccwAngle_radialProj_right h0 hu, Polygon.ccwAngle_self]
  have hrpv := K.ccwAngle_radialProj_right h0 (u := u) hv
  have hmem : ∀ z ∈ K.openCCWArc v u, Polygon.ccwAngle (toC u) (toC z) =
      Polygon.ccwAngle (toC u) (toC v) + Polygon.ccwAngle (toC v) (toC z) := fun z hz ↦
    ccwAngle_eq_add_of_add_lt_two_pi hu' hv' (Polygon.inOpenCCWSector_iff.mp hz.2).1
      (by linarith [(Polygon.inOpenCCWSector_iff.mp hz.2).2.2])
  refine ⟨?_, Set.disjoint_left.mpr fun z hz hp ↦ by
      rcases hp with rfl | rfl <;> linarith [(Polygon.inOpenCCWSector_iff.mp hz.2).2.1,
        (Polygon.inOpenCCWSector_iff.mp hz.2).2.2, hrpu, hrpv],
    Set.disjoint_left.mpr fun z h1 h2 ↦ by
      linarith [(Polygon.inOpenCCWSector_iff.mp h1.2).2.2,
        (Polygon.inOpenCCWSector_iff.mp h2.2).2.1, hmem z h2],
    Set.disjoint_left.mpr fun z hp hz ↦ by
      rcases hp with rfl | rfl <;> linarith [(Polygon.inOpenCCWSector_iff.mp hz.2).2.1,
        hmem _ hz, hrpu, hrpv, Polygon.ccwAngle_nonneg (toC u) (toC v)]⟩
  ext z; simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun hz_fr ↦ ?_, ?_⟩
  · have hz0 := toC_ne_zero (K.ne_zero_of_mem_frontier h0 hz_fr)
    rcases (Polygon.ccwAngle_nonneg (toC u) (toC z)).eq_or_lt with h0_eq | h0_lt
    · exact Or.inl (Or.inr (Or.inl (K.radialProj_eq_of_ccwAngle_eq_zero h0 hu hz_fr h0_eq.symm)))
    · rcases lt_trichotomy (Polygon.ccwAngle (toC u) (toC z))
          (Polygon.ccwAngle (toC u) (toC v)) with h_lt | h_eq | h_gt
      · exact Or.inl (Or.inl ⟨hz_fr, Polygon.inOpenCCWSector_iff.mpr ⟨hz0, h0_lt, h_lt⟩⟩)
      · exact Or.inl (Or.inr (Or.inr (K.radialProj_eq_of_ccwAngle_eq_zero h0 hv hz_fr
          (by linarith [Polygon.ccwAngle_add_ccwAngle hu' hz0 hv' h_eq.ge]))))
      · have := Polygon.ccwAngle_add_ccwAngle hu' hz0 hv' h_gt.le
        exact Or.inr ⟨hz_fr, Polygon.inOpenCCWSector_iff.mpr
          ⟨hz0, by linarith, by linarith [Polygon.ccwAngle_lt_two_pi (toC u) (toC z)]⟩⟩
  · rintro ((h | (rfl | rfl)) | h)
    exacts [h.1, K.radialProj_mem_frontier h0 hu, K.radialProj_mem_frontier h0 hv, h.1]

/-- **Antipodal boundary partition** of $\partial K$ by $u$ and $-u$. -/
theorem frontier_eq_openCCWArc_union_antipodal
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hu : u ≠ 0) :
    frontier (K : Set _) =
      K.openCCWArc u (-u) ∪ {K.radialProj u, K.radialProj (-u)} ∪ K.openCCWArc (-u) u ∧
      Disjoint (K.openCCWArc u (-u)) {K.radialProj u, K.radialProj (-u)} ∧
      Disjoint (K.openCCWArc u (-u)) (K.openCCWArc (-u) u) ∧
      Disjoint ({K.radialProj u, K.radialProj (-u)} : Set _) (K.openCCWArc (-u) u) :=
  K.frontier_eq_openCCWArc_union_complementary h0 hu (neg_ne_zero.mpr hu) <| by
    rw [map_neg, Polygon.ccwAngle_neg_right (toC_ne_zero hu)]; exact Real.pi_pos.ne'

/-- The *closed counterclockwise boundary arc* from direction $u$ to direction $v$. -/
noncomputable def closedCCWArc (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (u v : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  K.openCCWArc u v ∪ {K.radialProj u, K.radialProj v}

@[simp, grind =]
theorem mem_closedCCWArc_iff :
    z ∈ K.closedCCWArc u v ↔ z ∈ K.openCCWArc u v ∨ z = K.radialProj u ∨ z = K.radialProj v :=
  Iff.rfl

/-- Every closed counterclockwise boundary arc is Borel measurable. -/
theorem measurableSet_closedCCWArc : MeasurableSet (K.closedCCWArc u v) :=
  K.measurableSet_openCCWArc.union ((measurableSet_singleton _).union (measurableSet_singleton _))

/-- Angular characterization of `ConvexBody.closedCCWArc` for nonzero directions $u, v$. -/
theorem mem_closedCCWArc_iff_ccwAngle_le (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : u ≠ 0) (hv : v ≠ 0) : z ∈ K.closedCCWArc u v ↔ z ∈ frontier (K : Set _) ∧
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
          (Complex.orthonormalBasisOneI.repr.symm z) ≤
        Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
          (Complex.orthonormalBasisOneI.repr.symm v) := by
  refine ⟨?_, fun ⟨hz_fr, hle⟩ ↦ ?_⟩
  · rintro (hz | rfl | rfl)
    · exact ⟨hz.1, (Polygon.inOpenCCWSector_iff.mp hz.2).2.2.le⟩
    · exact ⟨K.radialProj_mem_frontier h0 hu, by
        change Polygon.ccwAngle (toC u) (toC (K.radialProj u)) ≤ _
        rw [K.ccwAngle_radialProj_right h0 hu, Polygon.ccwAngle_self]
        exact Polygon.ccwAngle_nonneg _ _⟩
    · exact ⟨K.radialProj_mem_frontier h0 hv, by
        change Polygon.ccwAngle (toC u) (toC (K.radialProj v)) ≤ _
        rw [K.ccwAngle_radialProj_right h0 hv]⟩
  · have hz0 := toC_ne_zero (K.ne_zero_of_mem_frontier h0 hz_fr)
    rcases (Polygon.ccwAngle_nonneg (toC u) (toC z)).eq_or_lt with h0_eq | h0_lt
    · exact Or.inr (Or.inl (K.radialProj_eq_of_ccwAngle_eq_zero h0 hu hz_fr h0_eq.symm))
    · rcases hle.eq_or_lt with heq | hlt
      · exact Or.inr (Or.inr (K.radialProj_eq_of_ccwAngle_eq_zero h0 hv hz_fr (by
          linarith [Polygon.ccwAngle_add_ccwAngle (toC_ne_zero hu) hz0 (toC_ne_zero hv) heq.ge])))
      · exact Or.inl ⟨hz_fr, Polygon.inOpenCCWSector_iff.mpr ⟨hz0, h0_lt, hlt⟩⟩

/-- The *short boundary arc* $[u, v]_K$: $\partial K$ intersected with the convex cone of $u, v$. -/
def shortArc (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v}

@[simp, grind =]
theorem mem_shortArc_iff :
    z ∈ K.shortArc u v ↔ z ∈ frontier (K : Set _) ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ z = a • u + b • v :=
  Iff.rfl

/-- Symmetry of the short boundary arc: $[u, v]_K = [v, u]_K$. -/
theorem shortArc_symm : K.shortArc u v = K.shortArc v u := by
  ext z; exact and_congr_right fun _ ↦
    ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by rw [h, add_comm]⟩⟩

/-- When `ccwAngle u v < π`, `shortArc u v = closedCCWArc u v`. -/
theorem shortArc_eq_closedCCWArc_of_lt_pi (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hlt : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) < π) : K.shortArc u v = K.closedCCWArc u v := by
  have hru : K.radialProj u ∈ K.shortArc u v := ⟨K.radialProj_mem_frontier h0 hu,
    (gauge (K : Set _) u)⁻¹, 0, inv_nonneg.mpr ((K.gauge_pos_iff h0).mpr hu).le, le_rfl,
    by simp [radialProj_def]⟩
  have hrv : K.radialProj v ∈ K.shortArc u v := ⟨K.radialProj_mem_frontier h0 hv,
    0, (gauge (K : Set _) v)⁻¹, le_rfl, inv_nonneg.mpr ((K.gauge_pos_iff h0).mpr hv).le,
    by simp [radialProj_def]⟩
  ext z; rw [mem_shortArc_iff, mem_closedCCWArc_iff]
  rcases (Polygon.ccwAngle_nonneg (toC u) (toC v)).eq_or_lt with h0_eq | h0_lt
  · obtain ⟨r, hr, hr_eq⟩ :=
      (Polygon.ccwAngle_eq_zero_iff (toC_ne_zero hu) (toC_ne_zero hv)).mp h0_eq.symm
    have hv_eq : v = r • u := toC.injective (by rwa [map_smul])
    refine ⟨fun ⟨hz_fr, a, b, ha, hb, hz⟩ ↦ Or.inr (Or.inl ?_), ?_⟩
    · have hab : 0 < a + b * r := (add_nonneg ha (mul_nonneg hb hr.le)).lt_of_ne' fun h ↦
        K.ne_zero_of_mem_frontier h0 hz_fr (by rw [hz, hv_eq, smul_smul, ← add_smul, h, zero_smul])
      rw [← K.radialProj_eq_self h0 hz_fr, hz, hv_eq, smul_smul, ← add_smul,
        K.radialProj_smul_of_pos hab]
    · rintro (hz | rfl | rfl)
      · exfalso; linarith [(Polygon.inOpenCCWSector_iff.mp hz.2).2.1,
          (Polygon.inOpenCCWSector_iff.mp hz.2).2.2, h0_eq]
      exacts [hru, hrv]
  · have huv_im := (Polygon.ccwAngle_mem_Ioo_pi_iff (toC u) (toC v)).mp ⟨h0_lt, hlt⟩
    refine ⟨fun ⟨hz_fr, a, b, ha, hb, hz⟩ ↦ ?_, ?_⟩
    · rcases ha.eq_or_lt with rfl | ha_pos
      · have hb_pos : 0 < b := hb.lt_of_ne' fun hb0 ↦
          K.ne_zero_of_mem_frontier h0 hz_fr (by simp [hz, hb0])
        exact Or.inr (Or.inr <| by
          rw [← K.radialProj_eq_self h0 hz_fr, hz, zero_smul, zero_add,
            K.radialProj_smul_of_pos hb_pos])
      · rcases hb.eq_or_lt with rfl | hb_pos
        · exact Or.inr (Or.inl <| by
            rw [← K.radialProj_eq_self h0 hz_fr, hz, zero_smul, add_zero,
              K.radialProj_smul_of_pos ha_pos])
        · exact Or.inl ⟨hz_fr, by
            have hsec := Polygon.inOpenCCWSector_of_pos_comb huv_im ha_pos hb_pos
            rwa [← map_smul, ← map_smul, ← map_add, ← hz] at hsec⟩
    · rintro (hz | rfl | rfl)
      · obtain ⟨a, b, ha, hb, heq⟩ := exists_pos_comb_of_inOpenCCWSector huv_im hz.2
        exact ⟨hz.1, a, b, ha.le, hb.le,
          toC.injective (by rw [map_add, map_smul, map_smul]; exact heq)⟩
      exacts [hru, hrv]

/-- When `π < ccwAngle u v`, `shortArc u v = closedCCWArc v u`. -/
theorem shortArc_eq_closedCCWArc_swap_of_pi_lt
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hu : u ≠ 0) (hv : v ≠ 0)
    (hgt : π < Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v)) : K.shortArc u v = K.closedCCWArc v u := by
  have := Polygon.ccwAngle_add_symm (toC_ne_zero hu) (toC_ne_zero hv) (Real.pi_pos.trans hgt).ne'
  rw [K.shortArc_symm, K.shortArc_eq_closedCCWArc_of_lt_pi h0 hv hu (by linarith)]
end BoundaryArcs

/-! ### Section 3: Brass Angular Measures -/

section AngularMeasure

variable {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {μ : Measure (EuclideanSpace ℝ (Fin 2))}
  {u v w : EuclideanSpace ℝ (Fin 2)}

/-- A Borel measure $\mu$ on $\mathbb{R}^2$ is a *Brass angular measure* for $K$ if
$\mu((\partial K)^c) = 0$, $\mu(\partial K) = 2\pi$, $\mu(-S) = \mu(S)$, and $\mu(\{x\}) = 0$. -/
def IsAngularMeasure (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Prop :=
  μ (frontier (K : Set (EuclideanSpace ℝ (Fin 2))))ᶜ = 0 ∧
    μ (frontier (K : Set (EuclideanSpace ℝ (Fin 2)))) = ENNReal.ofReal (2 * π) ∧
    (∀ s : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet s → μ (Neg.neg '' s) = μ s) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), μ {x} = 0)

@[simp, grind =]
theorem isAngularMeasure_iff : K.IsAngularMeasure μ ↔
    μ (frontier (K : Set _))ᶜ = 0 ∧ μ (frontier (K : Set _)) = ENNReal.ofReal (2 * π) ∧
      (∀ s : Set _, MeasurableSet s → μ (Neg.neg '' s) = μ s) ∧ (∀ x, μ {x} = 0) := Iff.rfl

/-- Total mass of a Brass angular measure on $\mathbb{R}^2$ is $2\pi$. -/
theorem IsAngularMeasure.measure_univ (hμ : K.IsAngularMeasure μ) :
    μ Set.univ = ENNReal.ofReal (2 * π) := by
  have h := measure_add_measure_compl (μ := μ)
    (isClosed_frontier (s := (K : Set (EuclideanSpace ℝ (Fin 2))))).measurableSet
  rw [hμ.2.1, hμ.1, add_zero] at h; exact h.symm

/-- Every Brass angular measure is finite. -/
theorem IsAngularMeasure.isFiniteMeasure (hμ : K.IsAngularMeasure μ) : IsFiniteMeasure μ :=
  ⟨by rw [hμ.measure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Every set has finite measure under a Brass angular measure. -/
theorem IsAngularMeasure.measure_ne_top (hμ : K.IsAngularMeasure μ) (s : Set _) : μ s ≠ ⊤ := by
  have := hμ.isFiniteMeasure; exact MeasureTheory.measure_ne_top μ s

/-- Oriented counterclockwise sector angle from $u$ to $v$ measured by $\mu$ on $\partial K$. -/
noncomputable def angularMeasureCCW (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (μ (K.openCCWArc u v)).toReal

/-- Definitional unfolding of `ConvexBody.angularMeasureCCW`. -/
theorem angularMeasureCCW_def : K.angularMeasureCCW μ u v = (μ (K.openCCWArc u v)).toReal := (rfl)

/-- Unoriented (convex) angle between $u$ and $v$ measured by $\mu$ on $\partial K$. -/
noncomputable def angularMeasureAngle (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  min (K.angularMeasureCCW μ u v) (K.angularMeasureCCW μ v u)

/-- Definitional unfolding of `ConvexBody.angularMeasureAngle`. -/
theorem angularMeasureAngle_def : K.angularMeasureAngle μ u v =
    min (K.angularMeasureCCW μ u v) (K.angularMeasureCCW μ v u) := (rfl)

/-- `ConvexBody.angularMeasureCCW` is always nonnegative. -/
theorem angularMeasureCCW_nonneg : 0 ≤ K.angularMeasureCCW μ u v := ENNReal.toReal_nonneg

@[simp, grind =]
theorem angularMeasureCCW_self : K.angularMeasureCCW μ u u = 0 := by simp [angularMeasureCCW_def]

/-- Positive scaling invariance of `ConvexBody.angularMeasureCCW`. -/
theorem angularMeasureCCW_smul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    K.angularMeasureCCW μ (r • u) (s • v) = K.angularMeasureCCW μ u v := by
  rw [angularMeasureCCW_def, angularMeasureCCW_def, K.openCCWArc_smul hr hs]

/-- Under a Brass angular measure, every oriented sector angle is at most $2\pi$. -/
theorem angularMeasureCCW_le_two_pi (hμ : K.IsAngularMeasure μ) :
    K.angularMeasureCCW μ u v ≤ 2 * π := by
  rw [angularMeasureCCW_def, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * π), ← hμ.2.1]
  exact ENNReal.toReal_mono (hμ.measure_ne_top _) (measure_mono K.openCCWArc_subset_frontier)

/-- Under a Brass angular measure, `angularMeasureCCW` equals the measure of `closedCCWArc`. -/
theorem angularMeasureCCW_eq_measure_closedCCWArc (hμ : K.IsAngularMeasure μ) :
    K.angularMeasureCCW μ u v = (μ (K.closedCCWArc u v)).toReal := by
  rw [angularMeasureCCW_def, closedCCWArc,
    measure_union_eq_of_null (measure_pair_eq_zero (hμ.2.2.2 _) (hμ.2.2.2 _))]

/-- Central symmetry of `ConvexBody.angularMeasureCCW`. -/
theorem angularMeasureCCW_neg (hSym : K.IsOriginSymmetric) (hμ : K.IsAngularMeasure μ) :
    K.angularMeasureCCW μ (-u) (-v) = K.angularMeasureCCW μ u v := by
  rw [angularMeasureCCW_def, angularMeasureCCW_def, ← K.image_neg_openCCWArc hSym,
    hμ.2.2.1 _ K.measurableSet_openCCWArc]

/-- Right monotonicity of `ConvexBody.angularMeasureCCW`. -/
theorem angularMeasureCCW_mono_right (hμ : K.IsAngularMeasure μ)
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm w) ≤
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.angularMeasureCCW μ u w ≤ K.angularMeasureCCW μ u v :=
  ENNReal.toReal_mono (hμ.measure_ne_top _) (measure_mono (K.openCCWArc_mono_right hle))

/-- Left monotonicity of `ConvexBody.angularMeasureCCW`. -/
theorem angularMeasureCCW_mono_left (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm w)
        (Complex.orthonormalBasisOneI.repr.symm v) ≤
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.angularMeasureCCW μ w v ≤ K.angularMeasureCCW μ u v :=
  ENNReal.toReal_mono (hμ.measure_ne_top _) (measure_mono (K.openCCWArc_mono_left hu hv hw hle))

/-- **Complementarity**: for non-codirectional nonzero $u, v$, $\mu(u, v) + \mu(v, u) = 2\pi$. -/
theorem angularMeasureCCW_add_symm (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) ≠ 0) :
    K.angularMeasureCCW μ u v + K.angularMeasureCCW μ v u = 2 * π := by
  obtain ⟨hpart, _, hd2, hd3⟩ := K.frontier_eq_openCCWArc_union_complementary h0 hu hv hne
  have htot := hμ.2.1
  rw [hpart, measure_union (Disjoint.union_left hd2 hd3) K.measurableSet_openCCWArc,
    measure_union_eq_of_null (measure_pair_eq_zero (hμ.2.2.2 _) (hμ.2.2.2 _))] at htot
  rw [angularMeasureCCW_def, angularMeasureCCW_def,
    ← ENNReal.toReal_add (hμ.measure_ne_top _) (hμ.measure_ne_top _), htot,
    ENNReal.toReal_ofReal (by positivity)]

/-- **Straight-angle identity**: $\mu(u, -u) = \pi$ for every nonzero $u$. -/
theorem angularMeasureCCW_antipodal (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0) : K.angularMeasureCCW μ u (-u) = π := by
  have hsum := K.angularMeasureCCW_add_symm h0 hμ hu (neg_ne_zero.mpr hu) <| by
    rw [map_neg, Polygon.ccwAngle_neg_right (toC_ne_zero hu)]; exact Real.pi_pos.ne'
  have heq : K.angularMeasureCCW μ (-u) u = K.angularMeasureCCW μ u (-u) := by
    simpa only [neg_neg] using K.angularMeasureCCW_neg (u := u) (v := -u) hSym hμ
  linarith

/-- **Sector additivity**: for $w$ strictly inside $(u, v)$, $\mu(u, w) + \mu(w, v) = \mu(u, v)$. -/
theorem angularMeasureCCW_add (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hpos : 0 < Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm w))
    (hlt : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm w) <
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.angularMeasureCCW μ u w + K.angularMeasureCCW μ w v = K.angularMeasureCCW μ u v := by
  obtain ⟨hpart, _, hd2, hd3⟩ := K.openCCWArc_union_partition h0 hu hv hw hpos hlt
  have hmeas : μ (K.openCCWArc u v) = μ (K.openCCWArc u w) + μ (K.openCCWArc w v) := by
    rw [hpart, measure_union (Disjoint.union_left hd2 hd3) K.measurableSet_openCCWArc,
      measure_union_eq_of_null (hμ.2.2.2 _)]
  rw [angularMeasureCCW_def, angularMeasureCCW_def, angularMeasureCCW_def,
    ← ENNReal.toReal_add (hμ.measure_ne_top _) (hμ.measure_ne_top _), hmeas]

/-- Any sector of counterclockwise angle at most $\pi$ has Brass angular measure at most $\pi$. -/
theorem angularMeasureCCW_le_pi_of_le_pi (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0)
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) ≤ π) : K.angularMeasureCCW μ u v ≤ π := by
  rw [← K.angularMeasureCCW_antipodal hSym h0 hμ hu]
  exact K.angularMeasureCCW_mono_right hμ (by
    rwa [map_neg, Polygon.ccwAngle_neg_right (toC_ne_zero hu)])

/-- Symmetry of `ConvexBody.angularMeasureAngle`. -/
theorem angularMeasureAngle_symm : K.angularMeasureAngle μ u v = K.angularMeasureAngle μ v u :=
  min_comm _ _

/-- `ConvexBody.angularMeasureAngle` is always nonnegative. -/
theorem angularMeasureAngle_nonneg : 0 ≤ K.angularMeasureAngle μ u v :=
  le_min K.angularMeasureCCW_nonneg K.angularMeasureCCW_nonneg

/-- Central symmetry of `ConvexBody.angularMeasureAngle`. -/
theorem angularMeasureAngle_neg_neg (hSym : K.IsOriginSymmetric) (hμ : K.IsAngularMeasure μ) :
    K.angularMeasureAngle μ (-u) (-v) = K.angularMeasureAngle μ u v := by
  rw [angularMeasureAngle_def, angularMeasureAngle_def,
    K.angularMeasureCCW_neg hSym hμ, K.angularMeasureCCW_neg hSym hμ]

/-- Every unoriented angle measured by a Brass angular measure is at most $\pi$. -/
theorem angularMeasureAngle_le_pi (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) (hu : u ≠ 0) (hv : v ≠ 0) : K.angularMeasureAngle μ u v ≤ π := by
  rw [angularMeasureAngle_def]
  by_cases hzero : Polygon.ccwAngle (toC u) (toC v) = 0
  · exact (min_le_left _ _).trans <| by
      rw [angularMeasureCCW_def, K.openCCWArc_eq_empty_of_ccwAngle_eq_zero hzero,
        measure_empty, ENNReal.toReal_zero]; exact Real.pi_pos.le
  · have := K.angularMeasureCCW_add_symm h0 hμ hu hv hzero
    rcases le_total (K.angularMeasureCCW μ u v) (K.angularMeasureCCW μ v u) with h | h <;>
      [rw [min_eq_left h]; rw [min_eq_right h]] <;> linarith

/-- When `ccwAngle u v ≤ π`, `angularMeasureAngle μ u v = angularMeasureCCW μ u v`. -/
theorem angularMeasureAngle_eq_ccw_of_le_pi (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsAngularMeasure μ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) ≤ π) :
    K.angularMeasureAngle μ u v = K.angularMeasureCCW μ u v := by
  rw [angularMeasureAngle_def]; apply min_eq_left
  by_cases hzero : Polygon.ccwAngle (toC u) (toC v) = 0
  · rw [angularMeasureCCW_def, K.openCCWArc_eq_empty_of_ccwAngle_eq_zero hzero,
      measure_empty, ENNReal.toReal_zero]; exact K.angularMeasureCCW_nonneg
  · linarith [K.angularMeasureCCW_add_symm h0 hμ hu hv hzero,
      K.angularMeasureCCW_le_pi_of_le_pi hSym h0 hμ hu hle]

/-- When `π ≤ ccwAngle u v`, `angularMeasureAngle μ u v = angularMeasureCCW μ v u`. -/
theorem angularMeasureAngle_eq_ccw_swap_of_pi_le (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsAngularMeasure μ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hge : π ≤ Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v)) :
    K.angularMeasureAngle μ u v = K.angularMeasureCCW μ v u := by
  have hle : Polygon.ccwAngle (toC v) (toC u) ≤ π := by
    linarith [Polygon.ccwAngle_add_symm (toC_ne_zero hu) (toC_ne_zero hv)
      (Real.pi_pos.trans_le hge).ne']
  rw [K.angularMeasureAngle_symm, K.angularMeasureAngle_eq_ccw_of_le_pi hSym h0 hμ hv hu hle]

/-- For non-antipodal nonzero $u, v$, `angularMeasureAngle μ u v = (μ (shortArc u v)).toReal`. -/
theorem angularMeasureAngle_eq_measure_shortArc (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsAngularMeasure μ)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hne_pi : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) ≠ π) :
    K.angularMeasureAngle μ u v = (μ (K.shortArc u v)).toReal := by
  rcases hne_pi.lt_or_gt with hlt | hgt
  · rw [K.angularMeasureAngle_eq_ccw_of_le_pi hSym h0 hμ hu hv hlt.le,
      K.angularMeasureCCW_eq_measure_closedCCWArc hμ,
      K.shortArc_eq_closedCCWArc_of_lt_pi h0 hu hv hlt]
  · rw [K.angularMeasureAngle_eq_ccw_swap_of_pi_le hSym h0 hμ hu hv hgt.le,
      K.angularMeasureCCW_eq_measure_closedCCWArc hμ,
      K.shortArc_eq_closedCCWArc_swap_of_pi_lt h0 hu hv hgt]
end AngularMeasure

/-! ### Section 4: Brass's Simple Polygon Angle-Sum Theorem and Sector Subdivision -/

section PolygonAndSubdivision

variable {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {μ : Measure (EuclideanSpace ℝ (Fin 2))}

private lemma ccwAngle_ne_zero_of_pos_le_angularMeasureCCW {x y : EuclideanSpace ℝ (Fin 2)}
    {c : ℝ} (hc : 0 < c) (hle : c ≤ K.angularMeasureCCW μ x y) :
    Polygon.ccwAngle (toC x) (toC y) ≠ 0 := fun h0 ↦ by
  rw [angularMeasureCCW_def, K.openCCWArc_eq_empty_of_ccwAngle_eq_zero h0,
    measure_empty, ENNReal.toReal_zero] at hle; linarith

/-- **Brass's simple-polygon interior angle-sum theorem**: for any Brass angular measure $\mu$ on
an origin-symmetric planar body $K$ with $0 \in \mathrm{int}(K)$, the interior $\mu$-angles of a
positively oriented simple $n$-gon sum to $(n - 2)\pi$. -/
theorem sum_angularMeasureCCW_polygon_eq (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsAngularMeasure μ)
    {n : ℕ} {P : Polygon ℂ n} (hP : P.IsPositivelyOriented) :
    ∑ i : Fin n, K.angularMeasureCCW μ (Complex.orthonormalBasisOneI.repr (P.outVec i))
        (Complex.orthonormalBasisOneI.repr (P.inVec i)) = ((n : ℝ) - 2) * π := by
  let e := Complex.orthonormalBasisOneI.repr
  refine hP.sum_sectorMeasure_eq (Φ := fun u v ↦ K.angularMeasureCCW μ (e u) (e v))
    (fun u hu ↦ by simpa [map_neg] using
      K.angularMeasureCCW_antipodal hSym h0 hμ ((map_ne_zero_iff e e.injective).mpr hu))
    (fun u v w hu hv hw hpos hlt ↦
      K.angularMeasureCCW_add h0 hμ ((map_ne_zero_iff e e.injective).mpr hu)
        ((map_ne_zero_iff e e.injective).mpr hv) ((map_ne_zero_iff e e.injective).mpr hw)
        (by simpa [e] using hpos) (by simpa [e] using hlt))
    (fun u v _ _ ↦ by simpa [map_neg] using K.angularMeasureCCW_neg (u := e u) (v := e v) hSym hμ)

/-- **Exact telescoping sum along a strictly ordered ray chain**. -/
theorem sum_angularMeasureCCW_chain_eq (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) {k : ℕ} {r : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)}
    (hr_ne : ∀ j, r j ≠ 0)
    (hr_mono : StrictMono fun j : Fin (k + 2) ↦
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm (r 0))
        (Complex.orthonormalBasisOneI.repr.symm (r j))) :
    ∑ j : Fin (k + 1), K.angularMeasureCCW μ (r j.castSucc) (r j.succ) =
      K.angularMeasureCCW μ (r 0) (r (Fin.last (k + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ j : Fin (k + 1),
        K.angularMeasureCCW μ (r j.castSucc.castSucc) (r j.castSucc.succ) =
        ∑ j : Fin (k + 1), K.angularMeasureCCW μ (r j.castSucc.castSucc) (r j.succ.castSucc) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Fin.castSucc_succ]
    rw [hcongr, ih (fun j ↦ hr_ne j.castSucc)
      (fun _ _ h ↦ hr_mono (Fin.castSucc_lt_castSucc_iff.mpr h)), Fin.castSucc_zero, Fin.succ_last]
    have hpos : 0 < Polygon.ccwAngle (toC (r 0)) (toC (r (Fin.last (k + 1)).castSucc)) := by
      have h := hr_mono (show (0 : Fin (k + 3)) < (Fin.last (k + 1)).castSucc by simp [Fin.lt_def])
      dsimp only at h; rwa [Polygon.ccwAngle_self] at h
    exact K.angularMeasureCCW_add h0 hμ (hr_ne 0) (hr_ne (Fin.last (k + 2)))
      (hr_ne (Fin.last (k + 1)).castSucc) hpos
      (hr_mono (show (Fin.last (k + 1)).castSucc < Fin.last (k + 2) by simp [Fin.lt_def]))

/-- **Ordered sector-subdivision inequality**: consecutive angles $\ge c$ give $(k+1)c \le \mu$. -/
theorem mul_le_angularMeasureCCW_of_chain (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) {k : ℕ} {r : Fin (k + 2) → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hr_ne : ∀ j, r j ≠ 0)
    (hr_mono : StrictMono fun j : Fin (k + 2) ↦
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm (r 0))
        (Complex.orthonormalBasisOneI.repr.symm (r j)))
    (hc : ∀ j : Fin (k + 1), c ≤ K.angularMeasureCCW μ (r j.castSucc) (r j.succ)) :
    ((k + 1 : ℕ) : ℝ) * c ≤ K.angularMeasureCCW μ (r 0) (r (Fin.last (k + 1))) := by
  rw [← K.sum_angularMeasureCCW_chain_eq h0 hμ hr_ne hr_mono]
  calc ((k + 1 : ℕ) : ℝ) * c = ∑ _j : Fin (k + 1), c := by simp
    _ ≤ ∑ j : Fin (k + 1), K.angularMeasureCCW μ (r j.castSucc) (r j.succ) :=
      Finset.sum_le_sum fun j _ ↦ hc j

/-- **Unordered interior-ray subdivision inequality**: $(|S| + 1) c \le \mu(u, v)$. -/
theorem mul_le_angularMeasureCCW_of_finset (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hμ : K.IsAngularMeasure μ) {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : 0 < Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v))
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {c : ℝ} (hc_pos : 0 < c)
    (hS_sec : ∀ w ∈ S, Polygon.InOpenCCWSector (Complex.orthonormalBasisOneI.repr.symm u)
      (Complex.orthonormalBasisOneI.repr.symm v) (Complex.orthonormalBasisOneI.repr.symm w))
    (h_pair : ∀ x ∈ insert u (insert v S), ∀ y ∈ insert u (insert v S), x ≠ y →
      c ≤ K.angularMeasureCCW μ x y) :
    ((S.card + 1 : ℕ) : ℝ) * c ≤ K.angularMeasureCCW μ u v := by
  classical
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Polygon.ccwAngle (toC u) (toC w)
  have hS_ne : ∀ w ∈ S, w ≠ 0 := fun w hw h0w ↦
    (Polygon.inOpenCCWSector_iff.mp (hS_sec w hw)).1 (by rw [h0w, map_zero])
  have hS_inj : Set.InjOn θ (S : Set _) := fun w₁ hw₁ w₂ hw₂ heq ↦ by_contra fun hne ↦ by
    have hadd := Polygon.ccwAngle_add_ccwAngle (toC_ne_zero hu)
      (toC_ne_zero (hS_ne w₂ hw₂)) (toC_ne_zero (hS_ne w₁ hw₁)) heq.le
    exact K.ccwAngle_ne_zero_of_pos_le_angularMeasureCCW hc_pos
      (h_pair w₁ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw₁))
        w₂ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw₂)) hne) (by linarith)
  let A := S.image θ; have hA_card : A.card = S.card := Finset.card_image_of_injOn hS_inj
  let emb : Fin S.card ↪o ℝ := A.orderEmbOfFin hA_card
  have hex : ∀ i : Fin S.card, ∃ w ∈ S, θ w = emb i := fun i ↦
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem A hA_card i)
  let pick : Fin S.card → EuclideanSpace ℝ (Fin 2) := fun i ↦ (hex i).choose
  have hpm : ∀ i, pick i ∈ S := fun i ↦ (hex i).choose_spec.1
  have hpθ : ∀ i, θ (pick i) = emb i := fun i ↦ (hex i).choose_spec.2
  let r : Fin (S.card + 2) → EuclideanSpace ℝ (Fin 2) := fun j ↦
    if hj0 : j.val = 0 then u else if hj : j.val - 1 < S.card then pick ⟨j.val - 1, hj⟩ else v
  have hr_mem : ∀ j, r j ∈ insert u (insert v S) := fun j ↦ by
    dsimp only [r]; split_ifs
    exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpm _)),
      Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)]
  have hr_ne : ∀ j, r j ≠ 0 := fun j ↦ by
    dsimp only [r]; split_ifs; exacts [hu, hS_ne _ (hpm _), hv]
  have hr_θ : ∀ j : Fin (S.card + 2), θ (r j) = if hj0 : j.val = 0 then 0
      else if hj : j.val - 1 < S.card then emb ⟨j.val - 1, hj⟩ else θ v := fun j ↦ by
    dsimp only [r]; split_ifs; exacts [Polygon.ccwAngle_self (toC u), hpθ _, rfl]
  have hr_mono : StrictMono fun j : Fin (S.card + 2) ↦
      Polygon.ccwAngle (toC (r 0)) (toC (r j)) := fun i j hij ↦ by
    change θ (r i) < θ (r j); rw [hr_θ i, hr_θ j]
    have hij' : i.val < j.val := hij; have := i.isLt; have := j.isLt
    split_ifs <;> try omega
    · rw [← hpθ]; exact (Polygon.inOpenCCWSector_iff.mp (hS_sec _ (hpm _))).2.1
    · exact emb.strictMono (Fin.mk_lt_mk.mpr (by omega))
    · rw [← hpθ]; exact (Polygon.inOpenCCWSector_iff.mp (hS_sec _ (hpm _))).2.2
  have hres := K.mul_le_angularMeasureCCW_of_chain h0 hμ hr_ne hr_mono fun j ↦
    h_pair (r j.castSucc) (hr_mem j.castSucc) (r j.succ) (hr_mem j.succ) fun heq ↦ by
      have hlt := hr_mono (Fin.castSucc_lt_succ (i := j)); dsimp only at hlt
      rw [heq] at hlt; exact lt_irrefl _ hlt
  rwa [show r 0 = u by simp [r], show r (Fin.last (S.card + 1)) = v by simp [r]] at hres

/-- **Cyclic separation bound**: pairwise oriented $\mu$-angle $\ge c > 0$ forces
$|S| c \le 2\pi$. -/
theorem card_mul_le_two_pi_of_pairwise_angularMeasureCCW
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsAngularMeasure μ)
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {c : ℝ}
    (hcard : 2 ≤ S.card) (hc_pos : 0 < c) (hS_ne : ∀ w ∈ S, w ≠ 0)
    (h_pair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c ≤ K.angularMeasureCCW μ x y) :
    (S.card : ℝ) * c ≤ 2 * π := by
  classical
  obtain ⟨u, huS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let S' := S.erase u
  have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huS]; omega)
  let θ : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ Polygon.ccwAngle (toC u) (toC w)
  have hθ_pos : ∀ w ∈ S', 0 < θ w := fun w hw ↦ (Polygon.ccwAngle_nonneg (toC u) (toC w)).lt_of_ne'
    (K.ccwAngle_ne_zero_of_pos_le_angularMeasureCCW hc_pos
      (h_pair u huS w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm))
  obtain ⟨v, hvS', hv_max⟩ := Finset.exists_max_image S' θ hS'_ne
  have hvS : v ∈ S := Finset.mem_of_mem_erase hvS'
  let T := S'.erase v
  have hT_card : T.card + 2 = S.card := by
    rw [Finset.card_erase_of_mem hvS', Finset.card_erase_of_mem huS]; omega
  have hT_sec : ∀ w ∈ T, Polygon.InOpenCCWSector (toC u) (toC v) (toC w) := fun w hw ↦ by
    have hwS' := Finset.mem_of_mem_erase hw; have hwS := Finset.mem_of_mem_erase hwS'
    have hlt : θ w < θ v := (hv_max w hwS').lt_of_ne fun heq ↦ by
      have hadd := Polygon.ccwAngle_add_ccwAngle (toC_ne_zero (hS_ne u huS))
        (toC_ne_zero (hS_ne v hvS)) (toC_ne_zero (hS_ne w hwS)) heq.le
      exact K.ccwAngle_ne_zero_of_pos_le_angularMeasureCCW hc_pos
        (h_pair w hwS v hvS (Finset.ne_of_mem_erase hw)) (by linarith)
    exact Polygon.inOpenCCWSector_iff.mpr ⟨toC_ne_zero (hS_ne w hwS), hθ_pos w hwS', hlt⟩
  have hsub : insert u (insert v T) ⊆ S := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · exact huS
    · rcases Finset.mem_insert.mp hx1 with rfl | hx2
      exacts [hvS, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)]
  have h1 := K.mul_le_angularMeasureCCW_of_finset h0 hμ (hS_ne u huS) (hS_ne v hvS)
    (hθ_pos v hvS') hc_pos hT_sec (fun x hx y hy hxy ↦ h_pair x (hsub hx) y (hsub hy) hxy)
  have h2 := h_pair v hvS u huS (Finset.ne_of_mem_erase hvS')
  have hsum := K.angularMeasureCCW_add_symm h0 hμ (hS_ne u huS) (hS_ne v hvS) (hθ_pos v hvS').ne'
  have hcard_eq : (S.card : ℝ) = ((T.card + 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show S.card = (T.card + 1) + 1 by omega)
  rw [hcard_eq]; linarith
end PolygonAndSubdivision

/-! ### Section 5: Fankhänel $B$-Measures and $B$-Domains -/

section BMeasure

variable {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} {μ : Measure (EuclideanSpace ℝ (Fin 2))}

/-- A Brass angular measure $\mu$ on $\partial K$ is a *Fankhänel $B$-measure* if
$x \dashv_K y$ for $x, y \in \partial K$ implies $\mu([x, y]_K) = \pi / 2$. -/
def IsBMeasure (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Prop :=
  K.IsAngularMeasure μ ∧ ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄,
    x ∈ frontier (K : Set _) → y ∈ frontier (K : Set _) →
      K.IsBirkhoffOrthogonal x y → K.angularMeasureAngle μ x y = π / 2

@[simp, grind =]
theorem isBMeasure_iff : K.IsBMeasure μ ↔ K.IsAngularMeasure μ ∧
    ∀ ⦃x y : EuclideanSpace ℝ (Fin 2)⦄, x ∈ frontier (K : Set _) → y ∈ frontier (K : Set _) →
      K.IsBirkhoffOrthogonal x y → K.angularMeasureAngle μ x y = π / 2 := Iff.rfl

/-- Under a $B$-measure, $x \dashv_K y$ with `ccwAngle x y ≤ π` gives `angularMeasureCCW = π/2`. -/
theorem IsBMeasure.angularMeasureCCW_eq_pi_div_two_of_le_pi (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsBMeasure μ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (hy : y ∈ frontier (K : Set _)) (hbo : K.IsBirkhoffOrthogonal x y)
    (hle : Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm x)
      (Complex.orthonormalBasisOneI.repr.symm y) ≤ π) : K.angularMeasureCCW μ x y = π / 2 := by
  rw [← K.angularMeasureAngle_eq_ccw_of_le_pi hSym h0 hμ.1
    (K.ne_zero_of_mem_frontier h0 hx) (K.ne_zero_of_mem_frontier h0 hy) hle]
  exact hμ.2 hx hy hbo

/-- Under a $B$-measure, $x \dashv_K y$ with `π ≤ ccwAngle x y` gives swap `= π/2`. -/
theorem IsBMeasure.angularMeasureCCW_swap_eq_pi_div_two_of_pi_le (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) (hμ : K.IsBMeasure μ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (hy : y ∈ frontier (K : Set _)) (hbo : K.IsBirkhoffOrthogonal x y)
    (hge : π ≤ Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm x)
      (Complex.orthonormalBasisOneI.repr.symm y)) : K.angularMeasureCCW μ y x = π / 2 := by
  rw [← K.angularMeasureAngle_eq_ccw_swap_of_pi_le hSym h0 hμ.1
    (K.ne_zero_of_mem_frontier h0 hx) (K.ne_zero_of_mem_frontier h0 hy) hge]
  exact hμ.2 hx hy hbo

private lemma inner_outerNormal_self_pos (hSym : K.IsOriginSymmetric) (hK : K.IsSmooth)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _)) :
    0 < ⟪K.outerNormal hK x, x⟫ := by
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior
    (0 : EuclideanSpace ℝ (Fin 2)) (hSym.zero_mem_interior hK.nonempty_interior)
  have hnorm := K.norm_outerNormal hK hx
  have hmem : (r / 2) • K.outerNormal hK x ∈ (K : Set _) := interior_subset <| hr_ball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hnorm,
      mul_one]; linarith
  have hle := K.inner_le_outerNormal hK hx hmem
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at hle; linarith

private lemma exists_birkhoffOrthogonal_rotated_normal (hSym : K.IsOriginSymmetric)
    (hK : K.IsSmooth) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (s : ℝ) (hs : s ≠ 0) : ∃ z ∈ frontier (K : Set _), K.IsBirkhoffOrthogonal x z ∧
      ∀ w : EuclideanSpace ℝ (Fin 2),
        Polygon.ccwAngle (toC w) (toC z) =
          Polygon.ccwAngle (toC w / toC (K.outerNormal hK x)) ((s : ℂ) * Complex.I) ∧
        Polygon.ccwAngle (toC z) (toC w) =
          Polygon.ccwAngle ((s : ℂ) * Complex.I) (toC w / toC (K.outerNormal hK x)) := by
  have h0 := hSym.zero_mem_interior hK.nonempty_interior
  set u := K.outerNormal hK x; have hu_norm : ‖u‖ = 1 := K.norm_outerNormal hK hx
  have hu' : toC u ≠ 0 := toC_ne_zero (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero))
  set w₀ := toC.symm ((s : ℂ) * Complex.I * toC u)
  have hw₀_eq : toC w₀ = (s : ℂ) * Complex.I * toC u := toC.apply_symm_apply _
  have hw₀_ne : w₀ ≠ 0 := fun h ↦
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero) hu'
      (by have h1 := congrArg toC h; rwa [hw₀_eq, map_zero] at h1)
  set z := K.radialProj w₀
  have hgw := (K.gauge_pos_iff h0).mpr hw₀_ne
  have hew : toC w₀ / toC u = (s : ℂ) * Complex.I := by rw [hw₀_eq, mul_div_cancel_right₀ _ hu']
  have huz : ⟪u, z⟫ = 0 := by
    rw [inner_eq_re_div_of_norm_eq_one u z hu_norm, show z = K.radialProj w₀ from rfl,
      radialProj_def, map_smul, Complex.real_smul, mul_div_assoc, hew]; simp
  refine ⟨z, K.radialProj_mem_frontier h0 hw₀_ne,
    (K.isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero hSym hK hx z).mpr huz, fun w ↦ ⟨?_, ?_⟩⟩
  · rw [show z = K.radialProj w₀ from rfl, K.ccwAngle_radialProj_right h0 hw₀_ne,
      ← ccwAngle_div_left hu', hew]
  · rw [show z = K.radialProj w₀ from rfl, radialProj_def, map_smul]
    have h1 := Polygon.ccwAngle_smul (inv_pos.mpr hgw) zero_lt_one (toC w₀) (toC w)
    rw [one_smul] at h1; rw [h1, ← ccwAngle_div_left hu', hew]

private lemma ccwAngle_I_le_of_re_pos_nonpos {a b : ℂ} (ha : 0 < a.re) (hb : b.re ≤ 0)
    (hb0 : b ≠ 0) :
    Polygon.ccwAngle a Complex.I < π ∧ Polygon.ccwAngle a Complex.I ≤ Polygon.ccwAngle a b := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hIa_im : 0 < (Complex.I / a).im := by
    rw [Complex.div_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_div, sub_zero]
    exact div_pos ha (Complex.normSq_pos.mpr ha0)
  refine ⟨((Polygon.ccwAngle_mem_Ioo_pi_iff a Complex.I).mpr hIa_im).2, ?_⟩
  by_contra hgt; push Not at hgt
  rcases (Polygon.ccwAngle_nonneg a b).eq_or_lt with h0 | h0
  · obtain ⟨r, hr, h⟩ := (Polygon.ccwAngle_eq_zero_iff ha0 hb0).mp h0.symm
    have : b.re = r * a.re := by simp [h]
    nlinarith
  · obtain ⟨s, _, hs, _, h⟩ := exists_pos_comb_of_inOpenCCWSector hIa_im
      (Polygon.inOpenCCWSector_iff.mpr ⟨hb0, h0, hgt⟩)
    have : b.re = s * a.re := by simp [h]
    nlinarith

private lemma ccwAngle_neg_I_le_of_re_pos_nonpos {a b : ℂ} (ha : 0 < a.re) (hb : b.re ≤ 0)
    (hb0 : b ≠ 0) : 0 < Polygon.ccwAngle (-Complex.I) a ∧ Polygon.ccwAngle (-Complex.I) a < π ∧
      Polygon.ccwAngle (-Complex.I) a ≤ Polygon.ccwAngle b a := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have h_im : 0 < (a / (-Complex.I)).im := by
    rw [div_neg, Complex.neg_im, Complex.div_im, Complex.I_re, Complex.I_im, mul_zero, zero_div,
      zero_sub, Complex.normSq_I, div_one, neg_neg, mul_one]; exact ha
  have hioo := (Polygon.ccwAngle_mem_Ioo_pi_iff (-Complex.I) a).mpr h_im
  refine ⟨hioo.1, hioo.2, ?_⟩
  by_contra hgt; push Not at hgt
  rcases (Polygon.ccwAngle_nonneg b a).eq_or_lt with h0 | h0
  · obtain ⟨r, hr, h⟩ := (Polygon.ccwAngle_eq_zero_iff hb0 ha0).mp h0.symm
    have : a.re = r * b.re := by simp [h]
    nlinarith
  · have := ccwAngle_add_eq_of_le_right (neg_ne_zero.mpr Complex.I_ne_zero) ha0 hb0 hgt.le
    obtain ⟨_, t, _, ht, h⟩ := exists_pos_comb_of_inOpenCCWSector h_im
      (Polygon.inOpenCCWSector_iff.mpr ⟨hb0, by linarith, by linarith⟩)
    have : b.re = t * a.re := by simp [h]
    nlinarith

/-- **Smooth $B$-domain separability lower bound (forward)**:
$\langle \nu_K(x), y \rangle \le 0 \implies \pi / 2 \le \mu(x, y)$. -/
theorem pi_div_two_le_angularMeasureCCW_of_inner_outerNormal_nonpos
    (hSym : K.IsOriginSymmetric) (hK : K.IsSmooth) (hμ : K.IsBMeasure μ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (hy : y ∈ frontier (K : Set _)) (hsep : ⟪K.outerNormal hK x, y⟫ ≤ 0) :
    π / 2 ≤ K.angularMeasureCCW μ x y := by
  have h0 := hSym.zero_mem_interior hK.nonempty_interior
  set u := K.outerNormal hK x; have hu_norm : ‖u‖ = 1 := K.norm_outerNormal hK hx
  have hu' : toC u ≠ 0 := toC_ne_zero (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero))
  obtain ⟨z, hz_fr, hbo, hz_ang⟩ :=
    exists_birkhoffOrthogonal_rotated_normal hSym hK hx 1 one_ne_zero
  have ha : 0 < (toC x / toC u).re := by
    rw [← inner_eq_re_div_of_norm_eq_one u x hu_norm]; exact inner_outerNormal_self_pos hSym hK hx
  have hb : (toC y / toC u).re ≤ 0 := by rwa [← inner_eq_re_div_of_norm_eq_one u y hu_norm]
  have ⟨hlt, hle⟩ := ccwAngle_I_le_of_re_pos_nonpos ha hb
    (div_ne_zero (toC_ne_zero (K.ne_zero_of_mem_frontier h0 hy)) hu')
  have hxz : Polygon.ccwAngle (toC x) (toC z) = Polygon.ccwAngle (toC x / toC u) Complex.I := by
    simpa [u] using (hz_ang x).1
  rw [← hμ.angularMeasureCCW_eq_pi_div_two_of_le_pi hSym h0 hx hz_fr hbo (hxz ▸ hlt.le)]
  exact K.angularMeasureCCW_mono_right hμ.1 (by
    change Polygon.ccwAngle (toC x) (toC z) ≤ Polygon.ccwAngle (toC x) (toC y)
    rwa [hxz, ← ccwAngle_div_left hu' (toC x) (toC y)])

/-- **Smooth $B$-domain separability lower bound (reverse)**:
$\langle \nu_K(x), y \rangle \le 0 \implies \pi / 2 \le \mu(y, x)$. -/
theorem pi_div_two_le_angularMeasureCCW_swap_of_inner_outerNormal_nonpos
    (hSym : K.IsOriginSymmetric) (hK : K.IsSmooth) (hμ : K.IsBMeasure μ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (hy : y ∈ frontier (K : Set _)) (hsep : ⟪K.outerNormal hK x, y⟫ ≤ 0) :
    π / 2 ≤ K.angularMeasureCCW μ y x := by
  have h0 := hSym.zero_mem_interior hK.nonempty_interior
  set u := K.outerNormal hK x; have hu_norm : ‖u‖ = 1 := K.norm_outerNormal hK hx
  have hu' : toC u ≠ 0 := toC_ne_zero (norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero))
  obtain ⟨z, hz_fr, hbo, hz_ang⟩ :=
    exists_birkhoffOrthogonal_rotated_normal hSym hK hx (-1) (by norm_num)
  have hx_ne := K.ne_zero_of_mem_frontier h0 hx; have hy_ne := K.ne_zero_of_mem_frontier h0 hy
  have hz_ne := K.ne_zero_of_mem_frontier h0 hz_fr
  have ha : 0 < (toC x / toC u).re := by
    rw [← inner_eq_re_div_of_norm_eq_one u x hu_norm]; exact inner_outerNormal_self_pos hSym hK hx
  have hb : (toC y / toC u).re ≤ 0 := by rwa [← inner_eq_re_div_of_norm_eq_one u y hu_norm]
  have ⟨hpos, hlt, hle⟩ := ccwAngle_neg_I_le_of_re_pos_nonpos ha hb
    (div_ne_zero (toC_ne_zero hy_ne) hu')
  have hzx : Polygon.ccwAngle (toC z) (toC x) = Polygon.ccwAngle (-Complex.I) (toC x / toC u) := by
    simpa [u] using (hz_ang x).2
  have hzx_val : K.angularMeasureCCW μ z x = π / 2 :=
    hμ.angularMeasureCCW_swap_eq_pi_div_two_of_pi_le hSym h0 hx hz_fr hbo (by
      have := Polygon.ccwAngle_add_symm (toC_ne_zero hz_ne) (toC_ne_zero hx_ne) (hzx ▸ hpos).ne'
      linarith [hzx, hlt])
  rw [← hzx_val]
  exact K.angularMeasureCCW_mono_left hμ.1 hy_ne hx_ne hz_ne (by
    change Polygon.ccwAngle (toC z) (toC x) ≤ Polygon.ccwAngle (toC y) (toC x)
    rwa [hzx, ← ccwAngle_div_left hu' (toC y) (toC x)])

/-- Under $\langle \nu_K(x), y \rangle \le 0$ on a smooth $B$-domain, the unoriented $B$-angle
between $x$ and $y$ is at least $\pi / 2$. -/
theorem pi_div_two_le_angularMeasureAngle_of_inner_outerNormal_nonpos
    (hSym : K.IsOriginSymmetric) (hK : K.IsSmooth) (hμ : K.IsBMeasure μ)
    {x y : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ frontier (K : Set _))
    (hy : y ∈ frontier (K : Set _)) (hsep : ⟪K.outerNormal hK x, y⟫ ≤ 0) :
    π / 2 ≤ K.angularMeasureAngle μ x y :=
  le_min (pi_div_two_le_angularMeasureCCW_of_inner_outerNormal_nonpos hSym hK hμ hx hy hsep)
    (pi_div_two_le_angularMeasureCCW_swap_of_inner_outerNormal_nonpos hSym hK hμ hx hy hsep)

/-- An origin-symmetric planar convex body $K$ with $0 \in \mathrm{int}(K)$ is a *$B$-domain* if
it admits a Fankhänel $B$-measure. -/
def IsBDomain (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Prop :=
  K.IsOriginSymmetric ∧ 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), K.IsBMeasure μ

@[simp, grind =]
theorem isBDomain_iff : K.IsBDomain ↔ K.IsOriginSymmetric ∧
    0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))) ∧
    ∃ μ : Measure (EuclideanSpace ℝ (Fin 2)), K.IsBMeasure μ := Iff.rfl

/-- **Smooth $B$-domain separable boundary bound**: any finite pairwise-separable subset of
$\partial K$ in a smooth $B$-domain has cardinality at most $4$. -/
theorem card_le_four_of_pairwise_inner_outerNormal_nonpos
    (hK : K.IsSmooth) (hB : K.IsBDomain) {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ x ∈ S, x ∈ frontier (K : Set _))
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ⟪K.outerNormal hK x, y⟫ ≤ 0) : S.card ≤ 4 := by
  obtain ⟨hSym, h0, μ, hμ⟩ := hB
  by_cases hle1 : S.card ≤ 1
  · omega
  · have hbound := K.card_mul_le_two_pi_of_pairwise_angularMeasureCCW h0 hμ.1 (c := π / 2)
      (by omega) (by positivity) (fun x hx ↦ K.ne_zero_of_mem_frontier h0 (hS x hx))
      (fun x hx y hy hxy ↦ pi_div_two_le_angularMeasureCCW_of_inner_outerNormal_nonpos
        hSym hK hμ (hS x hx) (hS y hy) (hsep x hx y hy hxy))
    exact_mod_cast (by nlinarith [Real.pi_pos] : (S.card : ℝ) ≤ 4)

end BMeasure

/-! ### Section 6: Radial Euclidean Angular Measure and Witnesses -/

section Witnesses

private lemma exp_repr_ne_zero (θ : ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 :=
  (map_ne_zero_iff Complex.orthonormalBasisOneI.repr
    Complex.orthonormalBasisOneI.repr.injective).mpr (Complex.exp_ne_zero _)

private lemma exp_repr_add_pi (θ : ℝ) :
    Complex.orthonormalBasisOneI.repr (Complex.exp (((θ + π : ℝ) : ℂ) * Complex.I)) =
      -Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [← map_neg]; congr 1
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

private lemma ccwAngle_exp_I_of_mem_Ico {u : ℂ} (hu : u ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * π)) : Polygon.ccwAngle u (Complex.exp ((θ : ℂ) * Complex.I)) =
      if Polygon.ccwAngle 1 u ≤ θ then θ - Polygon.ccwAngle 1 u
      else θ - Polygon.ccwAngle 1 u + 2 * π := by
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h1θ : Polygon.ccwAngle 1 (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
    simpa [one_smul, one_mul] using
      Polygon.ccwAngle_smul_mul_exp one_ne_zero zero_lt_one hθ.1 hθ.2
  split_ifs with hle
  · linarith [Polygon.ccwAngle_add_ccwAngle one_ne_zero hexp_ne hu (h1θ.symm ▸ hle)]
  · have := Polygon.ccwAngle_add_ccwAngle one_ne_zero hu hexp_ne (h1θ.symm ▸ (not_le.mp hle).le)
    linarith [Polygon.ccwAngle_add_symm hexp_ne hu (by linarith [not_le.mp hle])]

/-- The *radial Euclidean angular measure* on $\partial K$, pushing forward Lebesgue measure on
$[0, 2\pi)$ along $\theta \mapsto \mathrm{radialProj}_K(\cos\theta, \sin\theta)$. -/
noncomputable def radialEuclideanAngularMeasure (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Ico (0 : ℝ) (2 * π))).map fun θ : ℝ ↦
    K.radialProj (Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I)))

/-- Definitional unfolding of `ConvexBody.radialEuclideanAngularMeasure`. -/
theorem radialEuclideanAngularMeasure_def (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    K.radialEuclideanAngularMeasure =
      (volume.restrict (Set.Ico (0 : ℝ) (2 * π))).map fun θ : ℝ ↦
        K.radialProj (Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I))) :=
  (rfl)

private lemma measurable_radialProj_exp {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) : Measurable fun θ : ℝ ↦
      K.radialProj (Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I))) :=
  ((K.continuousOn_radialProj h0).comp_continuous
    (Complex.orthonormalBasisOneI.repr.continuous.comp (by fun_prop)) exp_repr_ne_zero).measurable

/-- For every origin-symmetric planar body $K$ with $0 \in \mathrm{int}(K)$,
`K.radialEuclideanAngularMeasure` is a Brass angular measure on $\partial K$. -/
theorem isAngularMeasure_radialEuclideanAngularMeasure
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))} (hSym : K.IsOriginSymmetric)
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2)))) :
    K.IsAngularMeasure K.radialEuclideanAngularMeasure := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    K.radialProj (Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I)))
  have hφ : Measurable φ := measurable_radialProj_exp h0
  have hfr : ∀ θ, φ θ ∈ frontier (K : Set _) := fun θ ↦
    K.radialProj_mem_frontier h0 (exp_repr_ne_zero θ)
  refine ⟨?_, ?_, fun s hs ↦ ?_, fun x ↦ ?_⟩
  · rw [radialEuclideanAngularMeasure_def,
      Measure.map_apply hφ isClosed_frontier.isOpen_compl.measurableSet]
    simp [show φ ⁻¹' (frontier (K : Set _))ᶜ = ∅ by ext θ; simp [hfr θ]]
  · rw [radialEuclideanAngularMeasure_def, Measure.map_apply hφ isClosed_frontier.measurableSet,
      show φ ⁻¹' frontier (K : Set _) = Set.univ by ext θ; simp [hfr θ],
      Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  · have hneg : MeasurableSet (Neg.neg '' s) := by simpa only [Set.image_neg_eq_neg] using hs.neg
    rw [radialEuclideanAngularMeasure_def, Measure.map_apply hφ hneg, Measure.map_apply hφ hs,
      Measure.restrict_apply (hφ hneg), Measure.restrict_apply (hφ hs)]
    have hshift : ∀ a b d : ℝ, (∀ θ, φ (θ + d) = -φ θ) →
        volume (φ ⁻¹' (Neg.neg '' s) ∩ Set.Ico (a + d) (b + d)) =
          volume (φ ⁻¹' s ∩ Set.Ico a b) := fun a b d hφd ↦ by
      have heq : (fun θ : ℝ ↦ θ + d) ⁻¹' (φ ⁻¹' (Neg.neg '' s) ∩ Set.Ico (a + d) (b + d)) =
          φ ⁻¹' s ∩ Set.Ico a b := by
        ext θ; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico, hφd,
          Set.image_neg_eq_neg, Set.neg_mem_neg]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
      rw [← heq]
      exact ((MeasureTheory.measurePreserving_add_right volume d).measure_preimage
        ((hφ hneg).inter measurableSet_Ico).nullMeasurableSet).symm
    have h1 := hshift π (2 * π) (-π) fun θ ↦ by
      have h := exp_repr_add_pi (θ - π); rw [sub_add_cancel] at h
      simp only [φ, ← sub_eq_add_neg, (neg_eq_iff_eq_neg.mpr h).symm, K.radialProj_neg hSym]
    have h2 := hshift 0 π π fun θ ↦ by simp only [φ, exp_repr_add_pi, K.radialProj_neg hSym]
    rw [show π + -π = 0 by ring, show 2 * π + -π = π by ring] at h1; rw [zero_add, ← two_mul] at h2
    rw [(Set.Ico_union_Ico_eq_Ico Real.pi_pos.le (by linarith [Real.pi_pos])).symm,
      Set.inter_union_distrib_left, Set.inter_union_distrib_left,
      measure_union (Set.Ico_disjoint_Ico_same.mono Set.inter_subset_right Set.inter_subset_right)
        ((hφ hneg).inter measurableSet_Ico),
      measure_union (Set.Ico_disjoint_Ico_same.mono Set.inter_subset_right Set.inter_subset_right)
        ((hφ hs).inter measurableSet_Ico), h1, h2, add_comm]
  · rw [radialEuclideanAngularMeasure_def, Measure.map_apply hφ (measurableSet_singleton x),
      Measure.restrict_apply (hφ (measurableSet_singleton x))]
    refine Set.Subsingleton.measure_zero ?_ volume
    rintro θ₁ ⟨h₁x, h₁⟩ θ₂ ⟨h₂x, h₂⟩
    obtain ⟨r, hr, hr_eq⟩ := (K.radialProj_eq_iff_exists_pos_smul h0
      (exp_repr_ne_zero θ₁) (exp_repr_ne_zero θ₂)).mp (h₁x.trans h₂x.symm)
    have hr1 : r = 1 := by
      have hn := congrArg norm hr_eq
      simp only [LinearIsometryEquiv.norm_map, Complex.norm_exp_ofReal_mul_I, norm_smul,
        Real.norm_of_nonneg hr.le, mul_one] at hn; exact hn.symm
    rw [hr1, one_smul] at hr_eq
    have ha := Polygon.ccwAngle_smul_mul_exp one_ne_zero zero_lt_one h₁.1 h₁.2
    have hb := Polygon.ccwAngle_smul_mul_exp one_ne_zero zero_lt_one h₂.1 h₂.2
    simp only [one_smul, one_mul] at ha hb
    rw [← ha, ← hb, Complex.orthonormalBasisOneI.repr.injective hr_eq]

/-- Oriented angles measured by `K.radialEuclideanAngularMeasure` equal `Polygon.ccwAngle`. -/
theorem angularMeasureCCW_radialEuclideanAngularMeasure
    {K : ConvexBody (EuclideanSpace ℝ (Fin 2))}
    (h0 : 0 ∈ interior (K : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    K.angularMeasureCCW K.radialEuclideanAngularMeasure u v =
      Polygon.ccwAngle (Complex.orthonormalBasisOneI.repr.symm u)
        (Complex.orthonormalBasisOneI.repr.symm v) := by
  let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦
    K.radialProj (Complex.orthonormalBasisOneI.repr (Complex.exp ((θ : ℂ) * Complex.I)))
  have hφ : Measurable φ := measurable_radialProj_exp h0
  set α : ℝ := Polygon.ccwAngle 1 (toC u); set δ : ℝ := Polygon.ccwAngle (toC u) (toC v)
  have hα0 := Polygon.ccwAngle_nonneg 1 (toC u); have hα2 := Polygon.ccwAngle_lt_two_pi 1 (toC u)
  have hδ0 := Polygon.ccwAngle_nonneg (toC u) (toC v)
  have hδ2 := Polygon.ccwAngle_lt_two_pi (toC u) (toC v)
  have hmem : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * π), φ θ ∈ K.openCCWArc u v ↔
      0 < (if α ≤ θ then θ - α else θ - α + 2 * π) ∧
        (if α ≤ θ then θ - α else θ - α + 2 * π) < δ := fun θ hθ ↦ by
    have hang : Polygon.ccwAngle (toC u) (toC (φ θ)) =
        if α ≤ θ then θ - α else θ - α + 2 * π := by
      dsimp only [φ]; rw [K.ccwAngle_radialProj_right h0 (exp_repr_ne_zero θ)]
      simpa only [toC, LinearIsometryEquiv.symm_apply_apply] using
        ccwAngle_exp_I_of_mem_Ico (toC_ne_zero hu) hθ
    rw [mem_openCCWArc_iff, Polygon.inOpenCCWSector_iff]
    exact ⟨fun ⟨_, _, h1, h2⟩ ↦ ⟨hang ▸ h1, hang ▸ h2⟩, fun ⟨h1, h2⟩ ↦
      ⟨K.radialProj_mem_frontier h0 (exp_repr_ne_zero θ),
        toC_ne_zero (K.radialProj_ne_zero h0 (exp_repr_ne_zero θ)),
        hang.symm ▸ h1, hang.symm ▸ h2⟩⟩
  rw [angularMeasureCCW_def, radialEuclideanAngularMeasure_def,
    Measure.map_apply hφ K.measurableSet_openCCWArc,
    Measure.restrict_apply (hφ K.measurableSet_openCCWArc)]
  rcases le_or_gt (α + δ) (2 * π) with hle | hgt
  · have hset : φ ⁻¹' K.openCCWArc u v ∩ Set.Ico 0 (2 * π) = Set.Ioo α (α + δ) := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      refine ⟨fun ⟨hm, hθ⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := (hmem θ hθ).mp hm
        split_ifs at h1 h2 with h <;> [exact ⟨by linarith, by linarith⟩; linarith [hθ.1]]
      · have hθ : θ ∈ Set.Ico 0 (2 * π) := ⟨by linarith, by linarith⟩
        exact ⟨(hmem θ hθ).mpr (by simp only [h1.le, ↓reduceIte]; exact ⟨by linarith, by linarith⟩),
          hθ⟩
    rw [hset, Real.volume_Ioo, add_sub_cancel_left, ENNReal.toReal_ofReal hδ0]
  · have hset : φ ⁻¹' K.openCCWArc u v ∩ Set.Ico 0 (2 * π) =
        Set.Ioo α (2 * π) ∪ Set.Ico 0 (α + δ - 2 * π) := by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_Ioo,
        Set.mem_Ico]
      refine ⟨fun ⟨hm, hθ⟩ ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨h1, h2⟩ := (hmem θ hθ).mp hm
        split_ifs at h1 h2 with h <;>
          [exact Or.inl ⟨by linarith, hθ.2⟩; exact Or.inr ⟨hθ.1, by linarith⟩]
      · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hθ : θ ∈ Set.Ico 0 (2 * π) := ⟨by linarith, h2⟩
          exact ⟨(hmem θ hθ).mpr (by
            rw [ite_eq_left (by linarith)]; exact ⟨by linarith, by linarith⟩), hθ⟩
        · have hθ : θ ∈ Set.Ico 0 (2 * π) := ⟨h1, by linarith⟩
          exact ⟨(hmem θ hθ).mpr (by
            rw [ite_eq_right (by linarith)]; exact ⟨by linarith, by linarith⟩), hθ⟩
    have hdisj : Disjoint (Set.Ioo α (2 * π)) (Set.Ico 0 (α + δ - 2 * π)) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.1, h2.2]
    rw [hset, measure_union hdisj measurableSet_Ico, Real.volume_Ioo, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show (2 * π - α) + (α + δ - 2 * π) = δ by ring, ENNReal.toReal_ofReal hδ0]

/-- Positive witness: `radialEuclideanAngularMeasure` on the unit disk is a $B$-measure. -/
theorem isBMeasure_unitDisk :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsBMeasure
      (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).radialEuclideanAngularMeasure := by
  let D : ConvexBody (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1 zero_le_one
  have hSym := isOriginSymmetric_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_le_one
  have hSmooth := isSmooth_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one
  have h0 := hSym.zero_mem_interior hSmooth.nonempty_interior
  refine ⟨D.isAngularMeasure_radialEuclideanAngularMeasure hSym h0, fun x y hx hy hbo ↦ ?_⟩
  have hnorm : ∀ z ∈ frontier (D : Set (EuclideanSpace ℝ (Fin 2))), ‖z‖ = 1 := fun z hz ↦ by
    simpa [D, coe_closedBall, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero,
      Metric.mem_sphere, dist_zero_right] using hz
  have hx1 := hnorm x hx; have hy1 := hnorm y hy
  have hinner : ⟪x, y⟫ = 0 := by
    have h1 := (D.isBirkhoffOrthogonal_iff_inner_outerNormal_eq_zero hSym hSmooth hx y).mp hbo
    rwa [outerNormal_unitBall_euclideanFinTwo hx1] at h1
  have hx_ne := D.ne_zero_of_mem_frontier h0 hx; have hy_ne := D.ne_zero_of_mem_frontier h0 hy
  have hre : (toC y / toC x).re = 0 := by rwa [← inner_eq_re_div_of_norm_eq_one x y hx1]
  have him_sq : (toC y / toC x).im ^ 2 = 1 := by
    have hns : Complex.normSq (toC y / toC x) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_div, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map, hy1, hx1, div_one, one_pow]
    rw [Complex.normSq_apply, hre] at hns; linarith
  rw [angularMeasureAngle_def, D.angularMeasureCCW_radialEuclideanAngularMeasure h0 hx_ne,
    D.angularMeasureCCW_radialEuclideanAngularMeasure h0 hy_ne]
  rcases sq_eq_one_iff.mp him_sq with hpos | hneg
  · have hxy : Polygon.ccwAngle (toC x) (toC y) = π / 2 := by
      rw [Polygon.ccwAngle_def, show toC y / toC x = Complex.I from
          Complex.ext (by rw [hre, Complex.I_re]) (by rw [hpos, Complex.I_im]),
        Complex.arg_I, ite_eq_left (by positivity)]
    have := Polygon.ccwAngle_add_symm (toC_ne_zero hx_ne) (toC_ne_zero hy_ne)
      (by rw [hxy]; positivity)
    rw [hxy]; exact min_eq_left (by linarith [Real.pi_pos])
  · have hxy : Polygon.ccwAngle (toC x) (toC y) = 3 * π / 2 := by
      rw [Polygon.ccwAngle_def, show toC y / toC x = -Complex.I from
          Complex.ext (by rw [hre, Complex.neg_re, Complex.I_re, neg_zero])
            (by rw [hneg, Complex.neg_im, Complex.I_im]),
        Complex.arg_neg_I, ite_eq_right (by linarith [Real.pi_pos])]; ring
    have hyx : Polygon.ccwAngle (toC y) (toC x) = π / 2 := by
      linarith [Polygon.ccwAngle_add_symm (toC_ne_zero hx_ne) (toC_ne_zero hy_ne)
        (by rw [hxy]; positivity)]
    rw [hxy, hyx]; exact min_eq_right (by linarith [Real.pi_pos])

/-- Positive witness: the closed unit disk in `EuclideanSpace ℝ (Fin 2)` is a $B$-domain. -/
theorem isBDomain_unitDisk :
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one).IsBDomain :=
  have hSym := isOriginSymmetric_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_le_one
  ⟨hSym, hSym.zero_mem_interior
    (isSmooth_closedBall_zero (E := EuclideanSpace ℝ (Fin 2)) zero_lt_one).nonempty_interior,
    _, isBMeasure_unitDisk⟩

/-- Negative witness: the zero measure is not a Brass angular measure for any planar body. -/
theorem not_isAngularMeasure_zero (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ¬ K.IsAngularMeasure 0 := fun hμ ↦ by
  have h := hμ.2.1; simp only [FunLike.coe_zero, Pi.zero_apply] at h
  exact lt_irrefl (0 : ENNReal) (h ▸ ENNReal.ofReal_pos.mpr (by positivity))

/-- Negative witness: a Dirac point mass fails atomlessness and is never a Brass angular measure. -/
theorem not_isAngularMeasure_dirac (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : ¬ K.IsAngularMeasure (Measure.dirac x) := fun hμ ↦ by
  have h := hμ.2.2.2 x; simp at h

/-- Negative witness for $B$-measures: the radial Euclidean angular measure on $[-1, 1]^2$ is a
Brass angular measure that is not a $B$-measure. -/
theorem not_isBMeasure_unitSquareEuclideanFinTwo_radialEuclidean :
    unitSquareEuclideanFinTwo.IsAngularMeasure
        unitSquareEuclideanFinTwo.radialEuclideanAngularMeasure ∧
      ¬ unitSquareEuclideanFinTwo.IsBMeasure
        unitSquareEuclideanFinTwo.radialEuclideanAngularMeasure := by
  have hSym := isOriginSymmetric_unitSquareEuclideanFinTwo
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (unitSquareEuclideanFinTwo : Set _) := by
    refine mem_interior.mpr ⟨Metric.ball 0 (1 / 2), fun z hz ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩; rw [Metric.mem_ball, dist_zero_right] at hz
    have h0' := abs_lt.mp ((PiLp.norm_apply_le z 0).trans_lt hz)
    have h1' := abs_lt.mp ((PiLp.norm_apply_le z 1).trans_lt hz)
    exact mem_unitSquareEuclideanFinTwo.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨unitSquareEuclideanFinTwo.isAngularMeasure_radialEuclideanAngularMeasure hSym h0,
    fun hB ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 2) :=
    EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hnot_int (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) (hzi : z i = 1)
      (h : z ∈ interior (unitSquareEuclideanFinTwo : Set _)) : False := by
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior z h
    have hmem : z + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ unitSquareEuclideanFinTwo :=
      interior_subset <| hr_ball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]; linarith
    fin_cases i
    · have hle := (mem_unitSquareEuclideanFinTwo.mp hmem).1.2
      simp only [Fin.zero_eta, Fin.isValue] at hzi hle; simp at hle; linarith
    · have hle := (mem_unitSquareEuclideanFinTwo.mp hmem).2.2
      simp only [Fin.mk_one, Fin.isValue] at hzi hle; simp at hle; linarith
  have hx_fr : x ∈ frontier (unitSquareEuclideanFinTwo : Set _) :=
    ⟨subset_closure (by simp [x]; norm_num), hnot_int 0 x (by simp [x])⟩
  have hy_fr : y ∈ frontier (unitSquareEuclideanFinTwo : Set _) :=
    ⟨subset_closure (by simp [y]), hnot_int 1 y (by simp [y])⟩
  have hnhds := mem_interior_iff_mem_nhds.mp h0
  have hbo : unitSquareEuclideanFinTwo.IsBirkhoffOrthogonal x y :=
    isBirkhoffOrthogonal_iff.mpr fun t ↦ by
      rw [(gauge_eq_one_iff_mem_frontier unitSquareEuclideanFinTwo.convex hnhds).mpr hx_fr]
      by_contra hlt; push Not at hlt
      exact hnot_int 0 (x + t • y) (by simp [x, y])
        ((gauge_lt_one_iff_mem_interior unitSquareEuclideanFinTwo.convex hnhds).mp hlt)
  have hang := hB.2 hx_fr hy_fr hbo
  have hx_ne := unitSquareEuclideanFinTwo.ne_zero_of_mem_frontier h0 hx_fr
  have hy_ne := unitSquareEuclideanFinTwo.ne_zero_of_mem_frontier h0 hy_fr
  have hdiv : toC y / toC x = (2 / 5 : ℂ) + (4 / 5 : ℂ) * Complex.I := by
    rw [show toC x = (1 : ℂ) + (1 / 2 : ℂ) * Complex.I by simp [toC, x],
      show toC y = Complex.I by simp [toC, y],
      div_eq_iff (fun h ↦ by have := congrArg Complex.re h; norm_num at this)]
    ring_nf; simp only [Complex.I_sq]; ring
  have hioo := (Polygon.ccwAngle_mem_Ioo_pi_iff (toC x) (toC y)).mpr (by rw [hdiv]; norm_num)
  rw [unitSquareEuclideanFinTwo.angularMeasureAngle_eq_ccw_of_le_pi hSym h0 hB.1 hx_ne hy_ne
      hioo.2.le,
    unitSquareEuclideanFinTwo.angularMeasureCCW_radialEuclideanAngularMeasure h0 hx_ne] at hang
  have hre := congrArg Complex.re (Polygon.norm_mul_exp_ccwAngle_mul_I (toC x) (toC y))
  rw [hang, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two, mul_zero, hdiv] at hre; norm_num at hre

/-- Negative witness: the non-origin-symmetric rectangle $[0, 1] \times [0, 2]$ is not a
$B$-domain. -/
theorem not_isBDomain_rectOneTwoEuclideanFinTwo : ¬ rectOneTwoEuclideanFinTwo.IsBDomain :=
  fun hB ↦ not_isOriginSymmetric_rectOneTwoEuclideanFinTwo hB.1
end Witnesses
end ConvexBody
