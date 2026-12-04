module

public import PaperLib.NumberTheory.Modular.ModularTorus
public import TauCeti.Analysis.Complex.UpperHalfPlane.IdealRegion

import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.FromTo
import TauCeti.NumberTheory.Modular

/-!
# Fundamental Ideal Quadrilateral and Geodesics on the Modular Torus

This module develops the ideal-polygon fundamental domain geometry and geodesic classification on
the once-punctured modular torus
$M = \mathbb{H} / [\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$:
* Closed and open ideal triangles `idealTriangleInfty x₁ x₂`, `openIdealTriangleInfty x₁ x₂` and
  ideal quadrilaterals `idealQuadInfty x₁ x₂ x₃`, `openIdealQuadInfty x₁ x₂ x₃` with a vertex at
  $\infty$, their interiors, closures, and hyperbolic areas $\pi$ and $2\pi$;
* The covolume fundamental-domain criterion for $[\mathrm{PSL}_2(\mathbb{Z}),
  \mathrm{PSL}_2(\mathbb{Z})]$ (`isFundamentalDomain_commutator_psl2z_iff_ae_covers` and
  `isFundamentalDomain_commutator_psl2z_tfae_of_locallyFinite`);
* The fundamental ideal quadrilateral $(-1, 0, 1, \infty)$ for
  $[\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$ together with its $[A]$- and
  $[B]$-side-gluing equations;
* Geodesics in `ModularTorus`: cusp-to-cusp geodesics, triviality of their $G$-stabilizers,
  equivalence of simplicity and injectivity for cusp-to-cusp geodesics, closed geodesics, and
  irrationality of closed-geodesic endpoints.

## Main declarations

- `ModularGroup.idealTriangleInfty`, `ModularGroup.openIdealTriangleInfty`,
  `ModularGroup.idealQuadInfty`, `ModularGroup.openIdealQuadInfty`,
  `ModularGroup.volume_idealTriangleInfty`, `ModularGroup.volume_idealQuadInfty`: ideal triangles
  and quadrilaterals with vertex at $\infty$ and their hyperbolic areas.
- `ModularGroup.commutatorPSL2ZRefDomain`,
  `ModularGroup.isFundamentalDomain_commutator_psl2z_iff_ae_covers`,
  `ModularGroup.isFundamentalDomain_commutator_psl2z_tfae`,
  `ModularGroup.isFundamentalDomain_commutator_psl2z_tfae_of_locallyFinite`: covolume
  fundamental-domain criteria for $[\mathrm{PSL}_2(\mathbb{Z}), \mathrm{PSL}_2(\mathbb{Z})]$.
- `ModularGroup.isFundamentalDomain_idealQuadInfty_neg_one_zero_one`,
  `ModularGroup.disjoint_smul_openIdealQuadInfty_neg_one_zero_one`,
  `ModularGroup.torusGenA_smul_re_eq_one`, `ModularGroup.torusGenB_smul_re_eq_neg_one`:
  fundamental ideal quadrilateral $(-1, 0, 1, \infty)$ and side gluings.
- `ModularGroup.torusGeodesic`, `ModularGroup.HasBothEndsInCusp`,
  `ModularGroup.IsSimpleTorusGeodesic`, `ModularGroup.IsClosedTorusGeodesic`,
  `ModularGroup.hasBothEndsInCusp_iff_exists_rat_mem_commutator`,
  `ModularGroup.isSimpleTorusGeodesic_iff_disjoint_of_hasBothEndsInCusp`,
  `ModularGroup.isSimpleTorusGeodesic_iff_injective_of_hasBothEndsInCusp`,
  `ModularGroup.isClosedTorusGeodesic_iff_exists_period`,
  `ModularGroup.not_hasBothEndsInCusp_of_isClosedTorusGeodesic`: cusp-to-cusp, simple, and closed
  geodesics on the modular torus.
-/

public section

noncomputable section

open Filter MeasureTheory Set UpperHalfPlane
open Matrix hiding mul_inv_rev zpow_neg zpow_neg_one zpow_add zpow_mul
open Matrix.ProjectiveSpecialLinearGroup (upperRightHom upperRightHom_smul_coe
  upperRightHom_smul_infty)
open Matrix.SpecialLinearGroup (dilation)
open scoped ENNReal MatrixGroups Modular OnePoint Pointwise Topology

namespace ModularGroup

private lemma psl2zToPSL2R_smul_set (γ : PSL(2, ℤ)) (s : Set ℍ) : psl2zToPSL2R γ • s = γ • s := by
  ext z; rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem, ← map_inv,
    UpperHalfPlane.psl2zToPSL2R_smul]

/-! ### Ideal Triangles and Ideal Quadrilaterals with a Vertex at `∞` -/

private lemma normSq_coe_sub_ofReal (z : ℍ) (c : ℝ) :
    Complex.normSq ((z : ℂ) - c) = (z.re - c) ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]
  have hre : ((z : ℂ) - (c : ℂ)).re = z.re - c := by simp
  have him : ((z : ℂ) - (c : ℂ)).im = z.im := by simp
  change _ * _ + _ * _ = _; rw [hre, him]; ring

private lemma normSq_coe_sub_mid (z : ℍ) (a b : ℝ) :
    Complex.normSq ((z : ℂ) - ((a : ℂ) + (b : ℂ)) / 2) = (z.re - (a + b) / 2) ^ 2 + z.im ^ 2 := by
  rw [← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, normSq_coe_sub_ofReal]

/-- The closed ideal triangle in `ℍ` with ideal vertices `x₁`, `x₂`, and `∞`. -/
def idealTriangleInfty (x₁ x₂ : ℝ) : Set ℍ :=
  TauCeti.UpperHalfPlane.idealRegionAbove ((x₁ + x₂) / 2) ((x₂ - x₁) / 2) x₁ x₂

theorem idealTriangleInfty_def (x₁ x₂ : ℝ) :
    idealTriangleInfty x₁ x₂ =
      TauCeti.UpperHalfPlane.idealRegionAbove ((x₁ + x₂) / 2) ((x₂ - x₁) / 2) x₁ x₂ := by rfl

@[simp, grind =] theorem mem_idealTriangleInfty_iff {x₁ x₂ : ℝ} {z : ℍ} :
    z ∈ idealTriangleInfty x₁ x₂ ↔
      x₁ ≤ z.re ∧ z.re ≤ x₂ ∧ ((x₂ - x₁) / 2) ^ 2 ≤ Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) := by
  simp [idealTriangleInfty, TauCeti.UpperHalfPlane.mem_idealRegionAbove_iff]

/-- The open ideal triangle in `ℍ` with ideal vertices `x₁`, `x₂`, and `∞`. -/
def openIdealTriangleInfty (x₁ x₂ : ℝ) : Set ℍ :=
  {z : ℍ | x₁ < z.re ∧ z.re < x₂ ∧ ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2)}

theorem openIdealTriangleInfty_def (x₁ x₂ : ℝ) :
    openIdealTriangleInfty x₁ x₂ = {z : ℍ | x₁ < z.re ∧ z.re < x₂ ∧
      ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2)} := by rfl

@[simp, grind =] theorem mem_openIdealTriangleInfty_iff {x₁ x₂ : ℝ} {z : ℍ} :
    z ∈ openIdealTriangleInfty x₁ x₂ ↔
      x₁ < z.re ∧ z.re < x₂ ∧ ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) := by
  rfl

/-- `idealTriangleInfty x₁ x₂` is measurable. -/
theorem measurableSet_idealTriangleInfty (x₁ x₂ : ℝ) : MeasurableSet (idealTriangleInfty x₁ x₂) :=
  TauCeti.UpperHalfPlane.measurableSet_idealRegionAbove _ _ _ _

/-- `idealTriangleInfty x₁ x₂` is closed in `ℍ`. -/
theorem isClosed_idealTriangleInfty (x₁ x₂ : ℝ) : IsClosed (idealTriangleInfty x₁ x₂) := by
  have heq : idealTriangleInfty x₁ x₂ = {z : ℍ | x₁ ≤ z.re} ∩ ({z : ℍ | z.re ≤ x₂} ∩
      {z : ℍ | ((x₂ - x₁) / 2) ^ 2 ≤ Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2)}) := by
    ext z; simp [Set.mem_inter_iff]
  rw [heq]
  exact (isClosed_le continuous_const UpperHalfPlane.continuous_re).inter
    ((isClosed_le UpperHalfPlane.continuous_re continuous_const).inter
      (isClosed_le continuous_const
        (Complex.continuous_normSq.comp (UpperHalfPlane.continuous_coe.sub continuous_const))))

/-- `openIdealTriangleInfty x₁ x₂` is open in `ℍ`. -/
theorem isOpen_openIdealTriangleInfty (x₁ x₂ : ℝ) : IsOpen (openIdealTriangleInfty x₁ x₂) :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
      (isOpen_lt continuous_const
        (Complex.continuous_normSq.comp (UpperHalfPlane.continuous_coe.sub continuous_const))))

private lemma not_mem_interior_of_tendsto_notMem {S : Set ℍ} {z : ℍ} {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → ℍ} (htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z)) (hout : ∀ t ∈ Ioo 0 δ, γ t ∉ S) :
    z ∉ interior S := fun hz ↦
  let ⟨t, ht1, ht2⟩ := ((htend.eventually (mem_interior_iff_mem_nhds.mp hz)).and
    (Ioo_mem_nhdsGT hδ)).exists
  hout t ht2 ht1

private lemma not_mem_interior_of_re_bound {S : Set ℍ} {x s : ℝ} (hs : s ^ 2 = 1)
    (hle : ∀ z ∈ S, s * (z.re - x) ≤ 0) {z : ℍ} (hz : z.re = x) : z ∉ interior S := by
  let γ : ℝ → ℍ := fun t ↦ ⟨(z : ℂ) + ((s * t : ℝ) : ℂ), by simp [z.im_pos]⟩
  have hγ0 : γ 0 = z := UpperHalfPlane.coe_injective (by simp [γ])
  have hc : Continuous γ := UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
    (continuous_const.add (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
  exact not_mem_interior_of_tendsto_notMem one_pos
    ((hγ0 ▸ (hc.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds) fun t ht hmem ↦ by
      have h := hle _ hmem; have hre : (γ t).re = x + s * t := by simp [γ, hz]
      rw [hre] at h; nlinarith [ht.1, hs]

private lemma not_mem_interior_of_normSq_le {S : Set ℍ} {c r : ℝ}
    (hle : ∀ z ∈ S, r ^ 2 ≤ Complex.normSq ((z : ℂ) - c)) {z : ℍ}
    (hz : Complex.normSq ((z : ℂ) - c) = r ^ 2) : z ∉ interior S := by
  let γ : ℝ → ℍ := fun t ↦ ⟨(z : ℂ) + ((max (-t) (-z.im / 2) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
    linarith [le_max_right (-t) (-z.im / 2), z.im_pos]⟩
  have hγ0 : γ 0 = z := UpperHalfPlane.coe_injective <| by
    simp [γ, max_eq_left (by linarith [z.im_pos] : -z.im / 2 ≤ 0)]
  have hc : Continuous γ := UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr
    (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_neg.max continuous_const)).mul continuous_const))
  exact not_mem_interior_of_tendsto_notMem (half_pos z.im_pos)
    ((hγ0 ▸ (hc.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds) fun t ht hmem ↦ by
      have hns := hle _ hmem
      have hmax : max (-t) (-z.im / 2) = -t := max_eq_left (by linarith [ht.2])
      rw [← hz, normSq_coe_sub_ofReal, normSq_coe_sub_ofReal] at hns
      have hre : (γ t).re = z.re := by simp [γ]
      have him : (γ t).im = z.im - t := by simp [γ, hmax]; ring
      rw [hre, him] at hns; nlinarith [ht.1, ht.2, z.im_pos]

/-- The interior of `idealTriangleInfty x₁ x₂` is `openIdealTriangleInfty x₁ x₂`. -/
theorem interior_idealTriangleInfty (x₁ x₂ : ℝ) :
    interior (idealTriangleInfty x₁ x₂) = openIdealTriangleInfty x₁ x₂ := by
  refine subset_antisymm ?_ (interior_maximal (fun z hz ↦
      mem_idealTriangleInfty_iff.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
    (isOpen_openIdealTriangleInfty x₁ x₂))
  intro z hz
  have hmem := mem_idealTriangleInfty_iff.mp (interior_subset hz)
  refine ⟨lt_of_le_of_ne hmem.1 (fun heq ↦ not_mem_interior_of_re_bound (s := -1) (by norm_num)
      (fun w hw ↦ by linarith [(mem_idealTriangleInfty_iff.mp hw).1]) heq.symm hz),
    lt_of_le_of_ne hmem.2.1 (fun heq ↦ not_mem_interior_of_re_bound (s := 1) (by norm_num)
      (fun w hw ↦ by linarith [(mem_idealTriangleInfty_iff.mp hw).2.1]) heq hz),
    lt_of_le_of_ne hmem.2.2 (fun heq ↦ not_mem_interior_of_normSq_le (c := (x₁ + x₂) / 2)
      (fun w hw ↦ by push_cast; exact (mem_idealTriangleInfty_iff.mp hw).2.2)
      (by push_cast; exact heq.symm) hz)⟩

/-- For `x₁ < x₂`, the ideal triangle `idealTriangleInfty x₁ x₂` has hyperbolic area `π`. -/
theorem volume_idealTriangleInfty {x₁ x₂ : ℝ} (h : x₁ < x₂) :
    volume (idealTriangleInfty x₁ x₂) = ENNReal.ofReal Real.pi := by
  have hr : 0 < (x₂ - x₁) / 2 := by linarith
  rw [idealTriangleInfty_def,
    TauCeti.UpperHalfPlane.volume_idealRegionAbove hr (by linarith) (by linarith),
    show (x₁ - (x₁ + x₂) / 2) / ((x₂ - x₁) / 2) = -1 by field_simp [hr.ne']; ring,
    show (x₂ - (x₁ + x₂) / 2) / ((x₂ - x₁) / 2) = 1 by field_simp [hr.ne']; ring,
    Real.arccos_neg_one, Real.arccos_one, sub_zero]

/-- The closed ideal quadrilateral in `ℍ` with ideal vertices `x₁`, `x₂`, `x₃`, and `∞`. -/
def idealQuadInfty (x₁ x₂ x₃ : ℝ) : Set ℍ :=
  idealTriangleInfty x₁ x₂ ∪ idealTriangleInfty x₂ x₃

theorem idealQuadInfty_def (x₁ x₂ x₃ : ℝ) :
    idealQuadInfty x₁ x₂ x₃ = idealTriangleInfty x₁ x₂ ∪ idealTriangleInfty x₂ x₃ := by rfl

/-- The open ideal quadrilateral in `ℍ` with ideal vertices `x₁`, `x₂`, `x₃`, and `∞`. -/
def openIdealQuadInfty (x₁ x₂ x₃ : ℝ) : Set ℍ :=
  {z : ℍ | x₁ < z.re ∧ z.re < x₃ ∧
    ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) ∧
    ((x₃ - x₂) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₂ + x₃) / 2)}

theorem openIdealQuadInfty_def (x₁ x₂ x₃ : ℝ) :
    openIdealQuadInfty x₁ x₂ x₃ = {z : ℍ | x₁ < z.re ∧ z.re < x₃ ∧
      ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) ∧
      ((x₃ - x₂) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₂ + x₃) / 2)} := by rfl

@[simp, grind =] theorem mem_openIdealQuadInfty_iff {x₁ x₂ x₃ : ℝ} {z : ℍ} :
    z ∈ openIdealQuadInfty x₁ x₂ x₃ ↔ x₁ < z.re ∧ z.re < x₃ ∧
      ((x₂ - x₁) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) ∧
      ((x₃ - x₂) / 2) ^ 2 < Complex.normSq ((z : ℂ) - (x₂ + x₃) / 2) := by rfl

private lemma normSq_sub_midpoint_ge_of_out {a b : ℝ} (hab : a ≤ b) {z : ℍ}
    (h : z.re ≤ a ∨ b ≤ z.re) : ((b - a) / 2) ^ 2 ≤ Complex.normSq ((z : ℂ) - (a + b) / 2) := by
  rw [normSq_coe_sub_mid]
  rcases h with hz | hz <;> nlinarith [sq_nonneg z.im, hab]

theorem mem_idealQuadInfty_iff {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) {z : ℍ} :
    z ∈ idealQuadInfty x₁ x₂ x₃ ↔ x₁ ≤ z.re ∧ z.re ≤ x₃ ∧
      ((x₂ - x₁) / 2) ^ 2 ≤ Complex.normSq ((z : ℂ) - (x₁ + x₂) / 2) ∧
      ((x₃ - x₂) / 2) ^ 2 ≤ Complex.normSq ((z : ℂ) - (x₂ + x₃) / 2) := by
  rw [idealQuadInfty_def, Set.mem_union, mem_idealTriangleInfty_iff, mem_idealTriangleInfty_iff]
  refine ⟨?_, fun ⟨h1, h2, h3, h4⟩ ↦ (le_total z.re x₂).imp (⟨h1, ·, h3⟩) (⟨·, h2, h4⟩)⟩
  rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
  · exact ⟨h1, h2.trans h₂₃.le, h3, normSq_sub_midpoint_ge_of_out h₂₃.le (Or.inl h2)⟩
  · exact ⟨h₁₂.le.trans h1, h2, normSq_sub_midpoint_ge_of_out h₁₂.le (Or.inr h1), h3⟩

/-- `idealQuadInfty x₁ x₂ x₃` is closed in `ℍ`. -/
theorem isClosed_idealQuadInfty (x₁ x₂ x₃ : ℝ) : IsClosed (idealQuadInfty x₁ x₂ x₃) :=
  (isClosed_idealTriangleInfty x₁ x₂).union (isClosed_idealTriangleInfty x₂ x₃)

/-- `idealQuadInfty x₁ x₂ x₃` is measurable. -/
theorem measurableSet_idealQuadInfty (x₁ x₂ x₃ : ℝ) : MeasurableSet (idealQuadInfty x₁ x₂ x₃) :=
  (measurableSet_idealTriangleInfty x₁ x₂).union (measurableSet_idealTriangleInfty x₂ x₃)

/-- `openIdealQuadInfty x₁ x₂ x₃` is open in `ℍ`. -/
theorem isOpen_openIdealQuadInfty (x₁ x₂ x₃ : ℝ) : IsOpen (openIdealQuadInfty x₁ x₂ x₃) :=
  (isOpen_lt continuous_const UpperHalfPlane.continuous_re).inter
    ((isOpen_lt UpperHalfPlane.continuous_re continuous_const).inter
      ((isOpen_lt continuous_const (Complex.continuous_normSq.comp
          (UpperHalfPlane.continuous_coe.sub continuous_const))).inter
        (isOpen_lt continuous_const (Complex.continuous_normSq.comp
          (UpperHalfPlane.continuous_coe.sub continuous_const)))))

/-- For `x₁ < x₂ < x₃`, the interior of `idealQuadInfty x₁ x₂ x₃` is
`openIdealQuadInfty x₁ x₂ x₃`. -/
theorem interior_idealQuadInfty {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    interior (idealQuadInfty x₁ x₂ x₃) = openIdealQuadInfty x₁ x₂ x₃ := by
  refine subset_antisymm ?_ (interior_maximal (fun z hz ↦
      (mem_idealQuadInfty_iff h₁₂ h₂₃).mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
    (isOpen_openIdealQuadInfty x₁ x₂ x₃))
  intro z hz
  have hmem := (mem_idealQuadInfty_iff h₁₂ h₂₃).mp (interior_subset hz)
  refine ⟨lt_of_le_of_ne hmem.1 (fun heq ↦ not_mem_interior_of_re_bound (s := -1) (by norm_num)
      (fun w hw ↦ by linarith [((mem_idealQuadInfty_iff h₁₂ h₂₃).mp hw).1]) heq.symm hz),
    lt_of_le_of_ne hmem.2.1 (fun heq ↦ not_mem_interior_of_re_bound (s := 1) (by norm_num)
      (fun w hw ↦ by linarith [((mem_idealQuadInfty_iff h₁₂ h₂₃).mp hw).2.1]) heq hz),
    lt_of_le_of_ne hmem.2.2.1 (fun heq ↦ not_mem_interior_of_normSq_le (c := (x₁ + x₂) / 2)
      (fun w hw ↦ by push_cast; exact ((mem_idealQuadInfty_iff h₁₂ h₂₃).mp hw).2.2.1)
      (by push_cast; exact heq.symm) hz),
    lt_of_le_of_ne hmem.2.2.2 (fun heq ↦ not_mem_interior_of_normSq_le (c := (x₂ + x₃) / 2)
      (fun w hw ↦ by push_cast; exact ((mem_idealQuadInfty_iff h₁₂ h₂₃).mp hw).2.2.2)
      (by push_cast; exact heq.symm) hz)⟩

/-- For `x₁ < x₂ < x₃`, the closure of `openIdealQuadInfty x₁ x₂ x₃` is
`idealQuadInfty x₁ x₂ x₃`. -/
theorem closure_openIdealQuadInfty {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    closure (openIdealQuadInfty x₁ x₂ x₃) = idealQuadInfty x₁ x₂ x₃ := by
  refine subset_antisymm (closure_minimal (fun z hz ↦
      (mem_idealQuadInfty_iff h₁₂ h₂₃).mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩)
    (isClosed_idealQuadInfty x₁ x₂ x₃)) fun z hz ↦ ?_
  have hmem := (mem_idealQuadInfty_iff h₁₂ h₂₃).mp hz
  let sgn : ℝ := if z.re ≤ (x₁ + x₃) / 2 then 1 else -1
  let γ : ℝ → ℍ := fun t ↦ ⟨(z : ℂ) + ((sgn * t ^ 2 : ℝ) : ℂ) +
      ((max t 0 : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one]
    linarith [le_max_right t 0, z.im_pos]⟩
  have hγ0 : γ 0 = z := UpperHalfPlane.coe_injective (by simp [γ])
  have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    have hcont : Continuous γ := UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr <|
      (continuous_const.add (Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_pow 2)))).add
        ((Complex.continuous_ofReal.comp (continuous_id.max continuous_const)).mul continuous_const)
    exact (hγ0 ▸ (hcont.continuousAt (x := 0)).tendsto).mono_left nhdsWithin_le_nhds
  refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
  let δ : ℝ := min (Real.sqrt ((x₃ - x₁) / 2)) (z.im / (2 * (x₃ - x₁) + 1))
  have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr (by linarith)) (div_pos z.im_pos (by linarith))
  obtain ⟨t, htU, htIoo⟩ := ((htend.eventually hU).and (Ioo_mem_nhdsGT hδ)).exists
  have htsq : t ^ 2 < (x₃ - x₁) / 2 := by
    have hpow := pow_lt_pow_left₀ (lt_of_lt_of_le htIoo.2 (min_le_left _ _)) htIoo.1.le
      (by norm_num : 2 ≠ 0)
    rwa [Real.sq_sqrt (by linarith)] at hpow
  have htz : t * (2 * (x₃ - x₁) + 1) < z.im :=
    (lt_div_iff₀ (by linarith : (0 : ℝ) < 2 * (x₃ - x₁) + 1)).mp
      (lt_of_lt_of_le htIoo.2 (min_le_right _ _))
  have hre_γ : (γ t).re = z.re + sgn * t ^ 2 := by
    change ((z : ℂ) + ((sgn * t ^ 2 : ℝ) : ℂ) + ((max t 0 : ℝ) : ℂ) * Complex.I).re = _
    simp only [Complex.add_re, UpperHalfPlane.coe_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
  have him_γ : (γ t).im = z.im + t := by
    change ((z : ℂ) + ((sgn * t ^ 2 : ℝ) : ℂ) + ((max t 0 : ℝ) : ℂ) * Complex.I).im = _
    simp only [Complex.add_im, UpperHalfPlane.coe_im, Complex.ofReal_im, add_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      max_eq_left htIoo.1.le]
  have hstrict : ∀ {c r : ℝ}, x₁ ≤ c → c ≤ x₃ → r ^ 2 ≤ Complex.normSq ((z : ℂ) - c) →
      r ^ 2 < Complex.normSq ((γ t : ℂ) - c) := fun {c r} hc1 hc3 hns ↦ by
    rw [normSq_coe_sub_ofReal] at hns ⊢; rw [hre_γ, him_γ]
    have hbd : (z.re - c) * sgn ≥ -(x₃ - x₁) := by
      by_cases hle : z.re ≤ (x₁ + x₃) / 2 <;> simp only [sgn, hle, ↓reduceIte] <;>
        nlinarith [hmem.1, hmem.2.1]
    nlinarith [htIoo.1, sq_nonneg (sgn * t ^ 2), hbd]
  refine ⟨γ t, htU, ?_, ?_, ?_, ?_⟩
  · by_cases hle : z.re ≤ (x₁ + x₃) / 2 <;> simp only [hre_γ, sgn, hle, ↓reduceIte] <;>
      linarith [hmem.1, sq_pos_of_pos htIoo.1, htsq]
  · by_cases hle : z.re ≤ (x₁ + x₃) / 2 <;> simp only [hre_γ, sgn, hle, ↓reduceIte] <;>
      linarith [hmem.2.1, sq_pos_of_pos htIoo.1, htsq]
  · have h2 := hstrict (c := (x₁ + x₂) / 2) (by linarith) (by linarith)
      (by push_cast; exact hmem.2.2.1)
    push_cast at h2; exact h2
  · have h2 := hstrict (c := (x₂ + x₃) / 2) (by linarith) (by linarith)
      (by push_cast; exact hmem.2.2.2)
    push_cast at h2; exact h2

/-- For `x₁ < x₂ < x₃`, `idealQuadInfty x₁ x₂ x₃` is regular closed. -/
theorem closure_interior_idealQuadInfty {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    closure (interior (idealQuadInfty x₁ x₂ x₃)) = idealQuadInfty x₁ x₂ x₃ := by
  rw [interior_idealQuadInfty h₁₂ h₂₃, closure_openIdealQuadInfty h₁₂ h₂₃]

/-- For `x₁ < x₂ < x₃`, the ideal quadrilateral `idealQuadInfty x₁ x₂ x₃` has hyperbolic area
`2π`. -/
theorem volume_idealQuadInfty {x₁ x₂ x₃ : ℝ} (h₁₂ : x₁ < x₂) (h₂₃ : x₂ < x₃) :
    volume (idealQuadInfty x₁ x₂ x₃) = ENNReal.ofReal (2 * Real.pi) := by
  have hinter : volume (idealTriangleInfty x₁ x₂ ∩ idealTriangleInfty x₂ x₃) = 0 :=
    measure_mono_null (fun z hz ↦ show z.re = x₂ from le_antisymm
      (mem_idealTriangleInfty_iff.mp hz.1).2.1 (mem_idealTriangleInfty_iff.mp hz.2).1)
      (TauCeti.UpperHalfPlane.volume_setOf_re_eq x₂)
  have hadd := measure_union_add_inter₀ (idealTriangleInfty x₁ x₂)
    (measurableSet_idealTriangleInfty x₂ x₃).nullMeasurableSet (μ := volume)
  rw [hinter, add_zero] at hadd
  rw [idealQuadInfty_def, hadd, volume_idealTriangleInfty h₁₂, volume_idealTriangleInfty h₂₃,
    ← ENNReal.ofReal_add Real.pi_nonneg Real.pi_nonneg, two_mul]

/-! ### Covolume Criterion for Fundamental Domains of `[PSL(2, ℤ), PSL(2, ℤ)]` -/

/-- Reference fundamental domain for `[PSL(2, ℤ), PSL(2, ℤ)]` built from six coset translates of
the standard open modular fundamental domain `ModularGroup.fdo`. -/
def commutatorPSL2ZRefDomain : Set ℍ :=
  ⋃ q : PSL(2, ℤ) ⧸ commutator PSL(2, ℤ), ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)

theorem commutatorPSL2ZRefDomain_def :
    commutatorPSL2ZRefDomain =
      ⋃ q : PSL(2, ℤ) ⧸ commutator PSL(2, ℤ),
        ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ) := by rfl

/-- `commutatorPSL2ZRefDomain` is a fundamental domain for `[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem isFundamentalDomain_commutatorPSL2ZRefDomain :
    MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) commutatorPSL2ZRefDomain volume :=
  ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo (commutator PSL(2, ℤ))

/-- The hyperbolic covolume of `[PSL(2, ℤ), PSL(2, ℤ)]` is `2π`. -/
theorem volume_commutatorPSL2ZRefDomain :
    volume commutatorPSL2ZRefDomain = ENNReal.ofReal (2 * Real.pi) := by
  have hdisj : Pairwise (Function.onFun (AEDisjoint volume)
      fun q : PSL(2, ℤ) ⧸ commutator PSL(2, ℤ) ↦
        ((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) := fun q₁ q₂ hne ↦
    ModularGroup.isFundamentalDomain_fdo.aedisjoint fun heq ↦ hne <| by
      rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂, inv_inj.mp heq]
  have hnull : ∀ q : PSL(2, ℤ) ⧸ commutator PSL(2, ℤ),
      NullMeasurableSet (((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) volume := fun q ↦
    ModularGroup.isFundamentalDomain_fdo.nullMeasurableSet_smul _
  rw [commutatorPSL2ZRefDomain_def, measure_iUnion₀ hdisj hnull]
  have hvol : ∀ q : PSL(2, ℤ) ⧸ commutator PSL(2, ℤ),
      volume (((q.out : PSL(2, ℤ)))⁻¹ • (ModularGroup.fdo : Set ℍ)) =
        ENNReal.ofReal (Real.pi / 3) := fun q ↦ by
    rw [MeasureTheory.measure_smul, ← measure_congr ModularGroup.fd_ae_eq_fdo,
      ModularGroup.volume_fd]
  simp_rw [hvol]
  have hcard : Nat.card (PSL(2, ℤ) ⧸ commutator PSL(2, ℤ)) = 6 := index_commutator_psl2z
  have : Finite (PSL(2, ℤ) ⧸ commutator PSL(2, ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  rw [ENNReal.tsum_const, ENat.card_eq_coe_natCard, hcard,
    show ((6 : ℕ) : ℕ∞).toENNReal = ENNReal.ofReal 6 from by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1; ring

/-- General covolume criterion: a measurable set `Q : Set ℍ` of hyperbolic area `2π` is a
fundamental domain for `[PSL(2, ℤ), PSL(2, ℤ)]` iff its translates cover `ℍ` a.e. -/
theorem isFundamentalDomain_commutator_psl2z_iff_ae_covers {Q : Set ℍ}
    (hQ_meas : MeasurableSet Q) (hQ_vol : volume Q = ENNReal.ofReal (2 * Real.pi)) :
    MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) Q volume ↔
      ∀ᵐ z ∂volume, ∃ γ ∈ commutator PSL(2, ℤ), γ • z ∈ Q := by
  refine ⟨fun hQ ↦ ?_, fun hcov ↦ ?_⟩
  · filter_upwards [hQ.ae_covers] with z ⟨γ, hγ⟩; exact ⟨γ.1, γ.2, hγ⟩
  · classical
    let G := commutator PSL(2, ℤ)
    let F₀ := commutatorPSL2ZRefDomain
    have hF₀ := isFundamentalDomain_commutatorPSL2ZRefDomain
    have hF₀_vol : volume F₀ = ENNReal.ofReal (2 * Real.pi) := volume_commutatorPSL2ZRefDomain
    let f : ℍ → ℝ≥0∞ := fun z ↦ ∑' γ : G, ((γ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) z
    have hf_ge : ∀ᵐ z ∂volume, 1 ≤ f z := by
      filter_upwards [hcov] with z ⟨γ, hγ, hz⟩
      have hz' : z ∈ (((⟨γ, hγ⟩ : G)⁻¹ : G) : PSL(2, ℤ)) • Q := by
        rw [Subgroup.coe_inv, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; exact hz
      simpa only [f, Set.indicator_of_mem hz'] using
        le_tsum (fun δ : G ↦ ((δ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ (1 : ℝ≥0∞)) z)
          (⟨γ, hγ⟩ : G)⁻¹
    have hmeas_ind : ∀ δ : G,
        Measurable (((δ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ (1 : ℝ≥0∞))) := fun δ ↦
      measurable_const.indicator (hQ_meas.const_smul _)
    have hf_shift : ∀ δ : G, ∀ z : ℍ, f (δ • z) = f z := fun δ z ↦ by
      refine ((Equiv.mulLeft δ).tsum_eq
        (fun γ ↦ ((γ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) (δ • z))).symm.trans
          (tsum_congr fun γ ↦ ?_)
      change (((δ * γ : G) : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) (δ • z) =
        ((γ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) z
      have hmem : δ • z ∈ ((δ * γ : G) : PSL(2, ℤ)) • Q ↔ z ∈ (γ : PSL(2, ℤ)) • Q := by
        rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
          Subgroup.coe_mul, mul_inv_rev, mul_smul, MulAction.subgroup_smul_def, inv_smul_smul]
      by_cases hz' : z ∈ (γ : PSL(2, ℤ)) • Q
      · rw [Set.indicator_of_mem (hmem.mpr hz'), Set.indicator_of_mem hz']
      · rw [Set.indicator_of_notMem (mt hmem.mp hz'), Set.indicator_of_notMem hz']
    have hint_shift : ∀ δ : G, ∫⁻ z in δ • F₀, f z ∂volume = volume (δ • F₀) := fun δ ↦ by
      have himg : ∫⁻ z in δ • F₀, f z ∂volume = ∫⁻ z in F₀, f (δ • z) ∂volume := by
        rw [show (δ • F₀ : Set ℍ) = (fun x : ℍ ↦ δ • x) '' F₀ from Set.image_smul.symm]
        exact ((measurePreserving_smul δ volume).setLIntegral_comp_emb
          (measurableEmbedding_const_smul δ) f F₀).symm
      rw [himg]; simp_rw [hf_shift δ]; rw [lintegral_tsum (fun γ ↦ (hmeas_ind γ).aemeasurable)]
      have hterm : ∀ γ : G,
          ∫⁻ z in F₀, ((γ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) z ∂volume =
            volume (Q ∩ ((γ⁻¹ : G) : PSL(2, ℤ)) • F₀) := fun γ ↦ by
        rw [lintegral_indicator (hQ_meas.const_smul (γ : PSL(2, ℤ))), setLIntegral_one,
          Measure.restrict_apply₀ (hQ_meas.const_smul (γ : PSL(2, ℤ))).nullMeasurableSet,
          ← MeasureTheory.measure_inter_inv_smul volume (γ : PSL(2, ℤ)) Q F₀, ← Subgroup.coe_inv]
      simp_rw [hterm]
      have hinv := (Equiv.inv G).tsum_eq (fun γ ↦ volume (Q ∩ (γ : PSL(2, ℤ)) • F₀))
      simp only [Equiv.inv_apply] at hinv
      rw [hinv]
      have hsum : ∑' γ : G, volume (Q ∩ (γ : PSL(2, ℤ)) • F₀) = volume Q := by
        simpa only [MulAction.subgroup_smul_def] using (hF₀.measure_eq_tsum' Q).symm
      simpa only [MulAction.subgroup_smul_def] using
        hsum.trans (hQ_vol.trans (hF₀_vol.symm.trans (MeasureTheory.measure_smul volume δ F₀).symm))
    have hf_ae_piece : ∀ δ : G, f =ᵐ[volume.restrict (δ • F₀)] 1 := fun δ ↦ by
      have hfin : ∫⁻ z in δ • F₀, (1 : ℍ → ℝ≥0∞) z ∂volume ≠ ⊤ := by
        change ∫⁻ _ in δ • F₀, (1 : ℝ≥0∞) ∂volume ≠ ⊤
        rw [setLIntegral_one, MeasureTheory.measure_smul, hF₀_vol]; exact ENNReal.ofReal_ne_top
      exact (ae_eq_of_ae_le_of_lintegral_le (ae_restrict_of_ae hf_ge) hfin
        (Measurable.tsum hmeas_ind).aemeasurable (by rw [hint_shift δ, setLIntegral_one])).symm
    have hf_ae : f =ᵐ[volume] 1 := hF₀.sum_restrict ▸ Measure.ae_sum_iff.mpr hf_ae_piece
    refine ⟨hQ_meas.nullMeasurableSet, ?_, fun γ₁ γ₂ hne ↦ ?_⟩
    · filter_upwards [hcov] with z ⟨γ, hγ, hz⟩; exact ⟨⟨γ, hγ⟩, hz⟩
    · refine measure_mono_null (t := {z : ℍ | f z ≠ 1}) (fun z ⟨hz1, hz2⟩ ↦ ?_) (ae_iff.mp hf_ae)
      change z ∈ (γ₁ : PSL(2, ℤ)) • Q at hz1; change z ∈ (γ₂ : PSL(2, ℤ)) • Q at hz2
      have hsum : ((γ₁ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) z +
          ((γ₂ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ 1) z ≤ f z := by
        have hle := sum_le_tsum
          (f := fun γ : G ↦ ((γ : PSL(2, ℤ)) • Q).indicator (fun _ ↦ (1 : ℝ≥0∞)) z)
          ({γ₁, γ₂} : Finset G)
        rwa [Finset.sum_pair hne] at hle
      rw [Set.indicator_of_mem hz1, Set.indicator_of_mem hz2] at hsum
      intro h1; rw [h1] at hsum; norm_num at hsum

private lemma isOpen_psl2z_smul {U : Set ℍ} (hU : IsOpen U) (γ : PSL(2, ℤ)) : IsOpen (γ • U) := by
  have hpre : γ • U = (fun z : ℍ ↦ (psl2zToPSL2R γ)⁻¹ • z) ⁻¹' U := by
    ext z; simp [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv]
  exact hpre ▸ hU.preimage (continuous_const_smul (psl2zToPSL2R γ)⁻¹)

private lemma isClosed_psl2z_smul {C : Set ℍ} (hC : IsClosed C) (γ : PSL(2, ℤ)) :
    IsClosed (γ • C) := by
  have hpre : γ • C = (fun z : ℍ ↦ (psl2zToPSL2R γ)⁻¹ • z) ⁻¹' C := by
    ext z; simp [Set.mem_smul_set_iff_inv_smul_mem, ← map_inv]
  exact hpre ▸ hC.preimage (continuous_const_smul (psl2zToPSL2R γ)⁻¹)

/-- Distinct `H`-translates of the interior of any fundamental domain `Q` for `H ≤ PSL(2, ℤ)` are
strictly disjoint. -/
theorem disjoint_smul_interior_of_isFundamentalDomain {H : Subgroup PSL(2, ℤ)} {Q : Set ℍ}
    (hQ : MeasureTheory.IsFundamentalDomain H Q volume) :
    ∀ γ ∈ H, γ ≠ 1 → Disjoint (γ • interior Q) (interior Q) := by
  intro γ hγ hne; rw [Set.disjoint_iff_inter_eq_empty]
  have haedisj := hQ.aedisjoint (i := (⟨γ, hγ⟩ : H)) (j := 1) (fun h ↦ hne (congrArg Subtype.val h))
  dsimp only [Function.onFun] at haedisj; rw [one_smul, MulAction.subgroup_smul_def] at haedisj
  exact ((isOpen_psl2z_smul isOpen_interior γ).inter isOpen_interior).eq_empty_of_measure_zero
    (measure_mono_null (Set.inter_subset_inter (Set.smul_set_mono interior_subset) interior_subset)
      haedisj)

/-- Three-way equivalence for measurable sets `Q` of hyperbolic area `2π` under the action of
`[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem isFundamentalDomain_commutator_psl2z_tfae {Q : Set ℍ} (hQ_meas : MeasurableSet Q)
    (hQ_vol : volume Q = ENNReal.ofReal (2 * Real.pi)) :
    List.TFAE
      [MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) Q volume,
       ∀ᵐ z ∂volume, ∃ γ ∈ commutator PSL(2, ℤ), γ • z ∈ Q,
       (∀ᵐ z ∂volume, ∃ γ ∈ commutator PSL(2, ℤ), γ • z ∈ Q) ∧
         ∀ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 → Disjoint (γ • interior Q) (interior Q)] := by
  tfae_have 1 ↔ 2 := isFundamentalDomain_commutator_psl2z_iff_ae_covers hQ_meas hQ_vol
  tfae_have 1 → 3 := fun h ↦
    ⟨(isFundamentalDomain_commutator_psl2z_iff_ae_covers hQ_meas hQ_vol).mp h,
      disjoint_smul_interior_of_isFundamentalDomain h⟩
  tfae_have 3 → 2 := fun h ↦ h.1
  tfae_finish

/-- Three-way pointwise equivalence for closed sets `Q` of hyperbolic area `2π` whose
`[PSL(2, ℤ), PSL(2, ℤ)]`-translates form a locally finite family. -/
theorem isFundamentalDomain_commutator_psl2z_tfae_of_locallyFinite {Q : Set ℍ}
    (hQ_closed : IsClosed Q)
    (hlf : LocallyFinite (fun γ : commutator PSL(2, ℤ) ↦ (γ : PSL(2, ℤ)) • Q))
    (hQ_vol : volume Q = ENNReal.ofReal (2 * Real.pi)) :
    List.TFAE
      [MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) Q volume,
       (⋃ γ ∈ commutator PSL(2, ℤ), γ • Q) = Set.univ,
       (⋃ γ ∈ commutator PSL(2, ℤ), γ • Q) = Set.univ ∧
         ∀ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 → Disjoint (γ • interior Q) (interior Q)] := by
  tfae_have 1 → 3 := fun hfd ↦ by
    refine ⟨?_, disjoint_smul_interior_of_isFundamentalDomain hfd⟩
    have hcl : IsClosed (⋃ γ : commutator PSL(2, ℤ), (γ : PSL(2, ℤ)) • Q) :=
      hlf.isClosed_iUnion fun γ ↦ isClosed_psl2z_smul hQ_closed γ
    have hcompl_zero : volume (⋃ γ : commutator PSL(2, ℤ), (γ : PSL(2, ℤ)) • Q)ᶜ = 0 := by
      refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hfd.ae_covers)
      rintro ⟨γ, hγ⟩
      exact hz (Set.mem_iUnion.mpr ⟨γ⁻¹, by
        rw [Subgroup.coe_inv, Set.mem_smul_set_iff_inv_smul_mem, inv_inv]; exact hγ⟩)
    have hempty := hcl.isOpen_compl.eq_empty_of_measure_zero hcompl_zero
    simpa [Set.iUnion_subtype] using compl_empty_iff.mp hempty
  tfae_have 3 → 2 := fun h ↦ h.1
  tfae_have 2 → 1 := fun hcov ↦
    (isFundamentalDomain_commutator_psl2z_iff_ae_covers hQ_closed.measurableSet hQ_vol).mpr <|
      ae_of_all volume fun z ↦ by
        rcases Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ z) with ⟨γ, hγ, hz⟩
        exact ⟨γ⁻¹, (commutator PSL(2, ℤ)).inv_mem hγ, (Set.mem_smul_set_iff_inv_smul_mem.mp hz :)⟩
  tfae_finish

/-- If a measurable set `Q` of area `2π` covers `ℍ` by its `[PSL(2, ℤ), PSL(2, ℤ)]`-translates,
then `Q` is a fundamental domain and distinct translates of `interior Q` are disjoint. -/
theorem isFundamentalDomain_commutator_psl2z_and_disjoint_interior_of_iUnion_eq_univ
    {Q : Set ℍ} (hQ_meas : MeasurableSet Q) (hQ_vol : volume Q = ENNReal.ofReal (2 * Real.pi))
    (hcov : (⋃ γ ∈ commutator PSL(2, ℤ), γ • Q) = Set.univ) :
    MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) Q volume ∧
      ∀ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 → Disjoint (γ • interior Q) (interior Q) := by
  have hae : ∀ᵐ z ∂volume, ∃ γ ∈ commutator PSL(2, ℤ), γ • z ∈ Q :=
    ae_of_all volume fun z ↦ by
      rcases Set.mem_iUnion₂.mp (hcov.symm ▸ Set.mem_univ z) with ⟨γ, hγ, hz'⟩
      exact ⟨γ⁻¹, (commutator PSL(2, ℤ)).inv_mem hγ, (Set.mem_smul_set_iff_inv_smul_mem.mp hz' :)⟩
  have hfd := (isFundamentalDomain_commutator_psl2z_iff_ae_covers hQ_meas hQ_vol).mpr hae
  exact ⟨hfd, disjoint_smul_interior_of_isFundamentalDomain hfd⟩

/-! ### The Fundamental Ideal Quadrilateral `(-1, 0, 1, ∞)` and Side Gluings -/

/-- The standard modular fundamental domain `ModularGroup.fd` lies inside
`idealQuadInfty (-1) 0 1`. -/
theorem fd_subset_idealQuadInfty_neg_one_zero_one :
    (ModularGroup.fd : Set ℍ) ⊆ idealQuadInfty (-1) 0 1 := by
  intro z ⟨h1, h2⟩
  obtain ⟨hre1, hre2⟩ := abs_le.mp h2
  rw [mem_idealQuadInfty_iff (by norm_num) (by norm_num),
    normSq_coe_sub_mid z (-1) 0, normSq_coe_sub_mid z 0 1]
  rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
  exact ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

private lemma S_smul_re_im (z : ℍ) :
    (S • z).re = -z.re / Complex.normSq (z : ℂ) ∧
      (S • z).im = z.im / Complex.normSq (z : ℂ) ∧
      Complex.normSq ((S • z : ℍ) : ℂ) = 1 / Complex.normSq (z : ℂ) := by
  have hcoe : ((S • z : ℍ) : ℂ) = -(z : ℂ)⁻¹ := by rw [UpperHalfPlane.modular_S_smul, neg_inv]
  exact ⟨by rw [← UpperHalfPlane.coe_re, hcoe, Complex.neg_re, Complex.inv_re]; simp; ring,
    by rw [← UpperHalfPlane.coe_im, hcoe, Complex.neg_im, Complex.inv_im]; simp; ring,
    by rw [hcoe, Complex.normSq_neg, Complex.normSq_inv, one_div]⟩

private lemma mem_idealTriangleInfty_neg_one_zero_iff {z : ℍ} :
    z ∈ idealTriangleInfty (-1) 0 ↔ -1 ≤ z.re ∧ z.re ≤ 0 ∧ -z.re ≤ Complex.normSq (z : ℂ) := by
  have h0 := normSq_coe_sub_ofReal z 0; simp only [Complex.ofReal_zero, sub_zero] at h0
  rw [mem_idealTriangleInfty_iff, normSq_coe_sub_mid z (-1) 0, h0]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

private lemma mem_idealTriangleInfty_zero_one_iff {z : ℍ} :
    z ∈ idealTriangleInfty 0 1 ↔ 0 ≤ z.re ∧ z.re ≤ 1 ∧ z.re ≤ Complex.normSq (z : ℂ) := by
  have h0 := normSq_coe_sub_ofReal z 0; simp only [Complex.ofReal_zero, sub_zero] at h0
  rw [mem_idealTriangleInfty_iff, normSq_coe_sub_mid z 0 1, h0]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith⟩⟩

/-- `[S]` maps the right ideal triangle `(0, 1, ∞)` onto the left ideal triangle `(-1, 0, ∞)`. -/
theorem coe_S_smul_idealTriangleInfty_zero_one :
    (S : PSL(2, ℤ)) • idealTriangleInfty 0 1 = idealTriangleInfty (-1) 0 := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, TauCeti.ModularGroup.coe_S_inv,
    UpperHalfPlane.pslMk_smul, mem_idealTriangleInfty_zero_one_iff,
    mem_idealTriangleInfty_neg_one_zero_iff]
  obtain ⟨hre, -, hns⟩ := S_smul_re_im z
  have hpos : 0 < Complex.normSq (z : ℂ) := UpperHalfPlane.normSq_pos z
  rw [hre, hns]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [le_div_iff₀ hpos] at h1; rw [div_le_iff₀ hpos] at h2
    rw [div_le_div_iff_of_pos_right hpos] at h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rw [le_div_iff₀ hpos]; linarith, by rw [div_le_iff₀ hpos]; linarith,
      by rw [div_le_div_iff_of_pos_right hpos]; linarith⟩

/-- The order-`3` elliptic element `[T] * [S]` preserves the ideal triangle `(0, 1, ∞)`. -/
theorem coe_T_mul_coe_S_smul_idealTriangleInfty_zero_one :
    ((T : PSL(2, ℤ)) * (S : PSL(2, ℤ))) • idealTriangleInfty 0 1 = idealTriangleInfty 0 1 := by
  have himg : ∀ z ∈ idealTriangleInfty 0 1,
      ((T : PSL(2, ℤ)) * (S : PSL(2, ℤ))) • z ∈ idealTriangleInfty 0 1 := fun z hz ↦ by
    rw [mem_idealTriangleInfty_zero_one_iff] at hz ⊢
    rw [mul_smul, UpperHalfPlane.pslMk_smul, UpperHalfPlane.pslMk_smul, ModularGroup.re_T_smul]
    obtain ⟨hre, him, _⟩ := S_smul_re_im z
    have hpos : 0 < Complex.normSq (z : ℂ) := UpperHalfPlane.normSq_pos z
    have hnsTS : Complex.normSq (((T • (S • z) : ℍ)) : ℂ) =
        (Complex.normSq (z : ℂ) - 2 * z.re + 1) / Complex.normSq (z : ℂ) := by
      have h0 := normSq_coe_sub_ofReal (T • (S • z)) 0
      simp only [Complex.ofReal_zero, sub_zero] at h0
      have hz0 := normSq_coe_sub_ofReal z 0; simp only [Complex.ofReal_zero, sub_zero] at hz0
      rw [h0, ModularGroup.re_T_smul, ModularGroup.im_T_smul, hre, him]
      field_simp [hpos.ne']; rw [hz0]; ring
    rw [hre, hnsTS]
    refine ⟨?_, ?_, ?_⟩
    · have hle1 := div_le_one_of_le₀ (by linarith [hz.2.2] : z.re ≤ Complex.normSq (z : ℂ)) hpos.le
      rw [neg_div]; linarith
    · linarith [div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1] : -z.re ≤ 0) hpos.le]
    · rw [show -z.re / Complex.normSq (z : ℂ) + 1 =
          (Complex.normSq (z : ℂ) - z.re) / Complex.normSq (z : ℂ) by field_simp [hpos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [hz.2.1]) hpos.le
  ext z; rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hz ↦ by have h := himg _ hz; rwa [← mul_smul, mul_inv_cancel, one_smul] at h,
    fun hz ↦ ?_⟩
  rw [TauCeti.ModularGroup.coe_T_mul_coe_S_inv, sq, mul_smul]; exact himg _ (himg _ hz)

/-- The `[PSL(2, ℤ), PSL(2, ℤ)]`-translates of `idealQuadInfty (-1) 0 1` cover `ℍ`. -/
theorem iUnion_commutator_psl2z_smul_idealQuadInfty_neg_one_zero_one :
    (⋃ γ ∈ commutator PSL(2, ℤ), γ • idealQuadInfty (-1) 0 1) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  obtain ⟨g₀, hg₀⟩ := ModularGroup.exists_smul_mem_fd z
  let g : PSL(2, ℤ) := (g₀ : PSL(2, ℤ))
  have hgz : g • z ∈ ModularGroup.fd := by rwa [UpperHalfPlane.pslMk_smul]
  obtain ⟨σ, hσg⟩ : ∃ σ : PSL(2, ℤ), (σ * g) • z ∈ idealTriangleInfty 0 1 := by
    rcases fd_subset_idealQuadInfty_neg_one_zero_one hgz with hleft | hright
    · rw [← coe_S_smul_idealTriangleInfty_zero_one, Set.mem_smul_set_iff_inv_smul_mem,
        TauCeti.ModularGroup.coe_S_inv, ← mul_smul] at hleft
      exact ⟨(S : PSL(2, ℤ)), hleft⟩
    · exact ⟨1, by simpa using hright⟩
  let h : PSL(2, ℤ) := σ * g
  let V : PSL(2, ℤ) := (T : PSL(2, ℤ)) * (S : PSL(2, ℤ))
  have hV_tri : ∀ n : ℕ, (V ^ n) • idealTriangleInfty 0 1 = idealTriangleInfty 0 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, ih, coe_T_mul_coe_S_smul_idealTriangleInfty_zero_one]
  have hcV : pslCharMod6Fun V = 4 := by
    rw [pslCharMod6Fun_mul, pslCharMod6Fun_coe_T, pslCharMod6Fun_coe_S]; decide
  have hcV2 : pslCharMod6Fun (V ^ 2) = 2 := by rw [sq, pslCharMod6Fun_mul, hcV]; decide
  have hcS : pslCharMod6Fun (S : PSL(2, ℤ)) = 3 := pslCharMod6Fun_coe_S
  have hcSV : pslCharMod6Fun ((S : PSL(2, ℤ)) * V) = 1 := by
    rw [pslCharMod6Fun_mul, hcS, hcV]; decide
  have hcSV2 : pslCharMod6Fun ((S : PSL(2, ℤ)) * V ^ 2) = 5 := by
    rw [pslCharMod6Fun_mul, hcS, hcV2]; decide
  have hcase : ∀ x : ZMod 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  obtain ⟨w, hwh0, hwsub⟩ : ∃ w : PSL(2, ℤ), pslCharMod6Fun (w * h) = 0 ∧
      w • idealTriangleInfty 0 1 ⊆ idealQuadInfty (-1) 0 1 := by
    rcases hcase (-pslCharMod6Fun h) with hx | hx | hx | hx | hx | hx
    · exact ⟨1, by rw [one_mul, neg_eq_zero.mp hx], by simp [idealQuadInfty_def]⟩
    · exact ⟨(S : PSL(2, ℤ)) * V, by rw [pslCharMod6Fun_mul, hcSV, ← hx]; simp,
        by rw [mul_smul, ← pow_one V, hV_tri 1, coe_S_smul_idealTriangleInfty_zero_one,
          idealQuadInfty_def]; exact Set.subset_union_left⟩
    · exact ⟨V ^ 2, by rw [pslCharMod6Fun_mul, hcV2, ← hx]; simp,
        by rw [hV_tri 2, idealQuadInfty_def]; exact Set.subset_union_right⟩
    · exact ⟨(S : PSL(2, ℤ)), by rw [pslCharMod6Fun_mul, hcS, ← hx]; simp,
        by rw [coe_S_smul_idealTriangleInfty_zero_one, idealQuadInfty_def]
           exact Set.subset_union_left⟩
    · exact ⟨V, by rw [pslCharMod6Fun_mul, hcV, ← hx]; simp,
        by rw [← pow_one V, hV_tri 1, idealQuadInfty_def]; exact Set.subset_union_right⟩
    · exact ⟨(S : PSL(2, ℤ)) * V ^ 2, by rw [pslCharMod6Fun_mul, hcSV2, ← hx]; simp,
        by rw [mul_smul, hV_tri 2, coe_S_smul_idealTriangleInfty_zero_one, idealQuadInfty_def]
           exact Set.subset_union_left⟩
  refine Set.mem_iUnion₂.mpr ⟨(w * h)⁻¹,
    (commutator PSL(2, ℤ)).inv_mem (mem_commutator_psl2z_iff.mpr hwh0), ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, mul_smul]
  exact hwsub (Set.smul_mem_smul_set hσg)

/-- The ideal quadrilateral `idealQuadInfty (-1) 0 1` is a fundamental domain for
`[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem isFundamentalDomain_idealQuadInfty_neg_one_zero_one :
    MeasureTheory.IsFundamentalDomain (commutator PSL(2, ℤ)) (idealQuadInfty (-1) 0 1) volume :=
  (isFundamentalDomain_commutator_psl2z_and_disjoint_interior_of_iUnion_eq_univ
    (measurableSet_idealQuadInfty _ _ _) (volume_idealQuadInfty (by norm_num) (by norm_num))
    iUnion_commutator_psl2z_smul_idealQuadInfty_neg_one_zero_one).1

/-- Distinct `[PSL(2, ℤ), PSL(2, ℤ)]`-translates of the open ideal quadrilateral
`openIdealQuadInfty (-1) 0 1` are disjoint. -/
theorem disjoint_smul_openIdealQuadInfty_neg_one_zero_one :
    ∀ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 →
      Disjoint (γ • openIdealQuadInfty (-1) 0 1) (openIdealQuadInfty (-1) 0 1) := by
  have h := (isFundamentalDomain_commutator_psl2z_and_disjoint_interior_of_iUnion_eq_univ
    (measurableSet_idealQuadInfty _ _ _) (volume_idealQuadInfty (by norm_num) (by norm_num))
    iUnion_commutator_psl2z_smul_idealQuadInfty_neg_one_zero_one).2
  rwa [interior_idealQuadInfty (by norm_num) (by norm_num)] at h

private lemma re_inv_add_sq (z : ℍ) (d : ℝ) (hd : d ^ 2 = 1) :
    (d - ((z : ℂ) + (d : ℂ))⁻¹.re = 0) ↔
      Complex.normSq ((z : ℂ) + (d / 2 : ℝ)) = (1 / 2) ^ 2 := by
  have hden : (z : ℂ) + (d : ℂ) ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [z.im_ne_zero] at him
  have hpos : 0 < Complex.normSq ((z : ℂ) + (d : ℂ)) := Complex.normSq_pos.mpr hden
  have hns1 := normSq_coe_sub_ofReal z (-d)
  simp only [Complex.ofReal_neg, sub_neg_eq_add] at hns1
  have hns2 := normSq_coe_sub_ofReal z (-(d / 2))
  simp only [Complex.ofReal_neg, sub_neg_eq_add] at hns2
  rw [show ((z : ℂ) + (d : ℂ))⁻¹.re = (z.re + d) / Complex.normSq ((z : ℂ) + (d : ℂ)) by
      simp [Complex.inv_re],
    sub_eq_zero, eq_comm, div_eq_iff hpos.ne', hns1, hns2]
  rcases sq_eq_one_iff.mp hd with rfl | rfl <;> constructor <;> intro h <;> nlinarith

/-- Side-gluing equation for `[torusGenA]`: `[A]` maps `Re z = 1` onto the semicircle bounding
`(-1, 0)`. -/
theorem torusGenA_smul_re_eq_one :
    (torusGenA : PSL(2, ℤ)) • {z : ℍ | z.re = 1} =
      {z : ℍ | Complex.normSq ((z : ℂ) + 1 / 2) = (1 / 2) ^ 2} := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  obtain ⟨ha00, ha01, ha10, ha11⟩ := torusGenA_inv_entries
  have hden : (z : ℂ) + 1 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [z.im_ne_zero] at him
  have hre : (torusGenA⁻¹ • z).re - 1 = 1 - ((z : ℂ) + (1 : ℝ))⁻¹.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.specialLinearGroup_apply]
    have hnum : (((torusGenA⁻¹ 0 0 : ℤ) : ℂ) * z + ((torusGenA⁻¹ 0 1 : ℤ) : ℂ)) /
        (((torusGenA⁻¹ 1 0 : ℤ) : ℂ) * z + ((torusGenA⁻¹ 1 1 : ℤ) : ℂ)) = 2 - ((z : ℂ) + 1)⁻¹ := by
      simp only [ha00, ha01, ha10, ha11, Int.cast_ofNat, Int.cast_one, one_mul]
      field_simp [hden]; ring
    change (((((torusGenA⁻¹ 0 0 : ℤ) : ℂ) * z + ((torusGenA⁻¹ 0 1 : ℤ) : ℂ)) /
        (((torusGenA⁻¹ 1 0 : ℤ) : ℂ) * z + ((torusGenA⁻¹ 1 1 : ℤ) : ℂ)))).re - 1 = _
    rw [hnum, Complex.sub_re]; simp; ring
  rw [← sub_eq_zero, hre]; simpa using re_inv_add_sq z 1 (by norm_num)

/-- Side-gluing equation for `[torusGenB]`: `[B]` maps `Re z = -1` onto the semicircle bounding
`(0, 1)`. -/
theorem torusGenB_smul_re_eq_neg_one :
    (torusGenB : PSL(2, ℤ)) • {z : ℍ | z.re = -1} =
      {z : ℍ | Complex.normSq ((z : ℂ) - 1 / 2) = (1 / 2) ^ 2} := by
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← QuotientGroup.mk_inv, UpperHalfPlane.pslMk_smul,
    Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  obtain ⟨hb00, hb01, hb10, hb11⟩ := torusGenB_inv_entries
  have hden : (z : ℂ) - 1 ≠ 0 := fun h ↦ by
    have him := congrArg Complex.im h; simp [z.im_ne_zero] at him
  have hden' : -(z : ℂ) + 1 ≠ 0 := fun h ↦ hden (by linear_combination -h)
  have hre : (torusGenB⁻¹ • z).re - (-1) = -1 - ((z : ℂ) + ((-1 : ℝ) : ℂ))⁻¹.re := by
    rw [← UpperHalfPlane.coe_re, UpperHalfPlane.specialLinearGroup_apply]
    have hnum : (((torusGenB⁻¹ 0 0 : ℤ) : ℂ) * z + ((torusGenB⁻¹ 0 1 : ℤ) : ℂ)) /
        (((torusGenB⁻¹ 1 0 : ℤ) : ℂ) * z + ((torusGenB⁻¹ 1 1 : ℤ) : ℂ)) =
        -2 - ((z : ℂ) - 1)⁻¹ := by
      simp only [hb00, hb01, hb10, hb11, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul]
      field_simp [hden, hden']; ring
    change (((((torusGenB⁻¹ 0 0 : ℤ) : ℂ) * z + ((torusGenB⁻¹ 0 1 : ℤ) : ℂ)) /
        (((torusGenB⁻¹ 1 0 : ℤ) : ℂ) * z + ((torusGenB⁻¹ 1 1 : ℤ) : ℂ)))).re - (-1) = _
    rw [hnum, Complex.sub_re]; simp [sub_eq_add_neg]; ring
  rw [← sub_eq_zero, hre]
  have h := re_inv_add_sq z (-1) (by norm_num)
  rw [show ((-1 : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num] at h
  simpa [sub_eq_add_neg] using h

/-! ### Geodesics in `ModularTorus`: Cusp-to-Cusp, Simple, and Closed Geodesics -/

/-- The unit-speed geodesic curve `ℝ → ModularTorus` obtained by projecting `geodesicLine g`. -/
def torusGeodesic (g : PSL(2, ℝ)) : ℝ → ModularTorus :=
  modularTorusProj ∘ TauCeti.UpperHalfPlane.geodesicLine g

theorem torusGeodesic_def (g : PSL(2, ℝ)) :
    torusGeodesic g = modularTorusProj ∘ TauCeti.UpperHalfPlane.geodesicLine g := by rfl

@[simp] theorem torusGeodesic_apply (g : PSL(2, ℝ)) (t : ℝ) :
    torusGeodesic g t = modularTorusProj (TauCeti.UpperHalfPlane.geodesicLine g t) := by rfl

/-- A geodesic `geodesicLine g` has both ideal endpoints in the rational cusp set `isCusp`. -/
def HasBothEndsInCusp (g : PSL(2, ℝ)) : Prop :=
  isCusp (g • ((0 : ℝ) : OnePoint ℝ)) ∧ isCusp (g • (∞ : OnePoint ℝ))

theorem hasBothEndsInCusp_def (g : PSL(2, ℝ)) :
    HasBothEndsInCusp g ↔ isCusp (g • ((0 : ℝ) : OnePoint ℝ)) ∧ isCusp (g • (∞ : OnePoint ℝ)) := by
  rfl

/-- Positive witness: the imaginary axis (`g = 1`) has both ideal endpoints in the cusp. -/
theorem hasBothEndsInCusp_one : HasBothEndsInCusp (1 : PSL(2, ℝ)) :=
  ⟨by simpa using isCusp_ratCast 0, by simp⟩

/-- A geodesic has both ends in the cusp iff some `[PSL(2, ℤ), PSL(2, ℤ)]`-translate maps it to a
vertical geodesic above a rational point `r : ℚ`. -/
theorem hasBothEndsInCusp_iff_exists_rat_mem_commutator {g : PSL(2, ℝ)} :
    HasBothEndsInCusp g ↔
      ∃ γ ∈ commutator PSL(2, ℤ), ∃ (r : ℚ) (s : ℝ),
        psl2zToPSL2R γ * g = upperRightHom (r : ℝ) * ↑(dilation s) := by
  constructor
  · rintro ⟨h0, hinf⟩
    obtain ⟨γ, hγ, hγinf⟩ := exists_commutator_psl2z_smul_eq_of_isCusp hinf isCusp_infty
    have h0' : isCusp ((psl2zToPSL2R γ * g) • ((0 : ℝ) : OnePoint ℝ)) := by
      rw [mul_smul, isCusp_psl2z_smul_iff]; exact h0
    have hinf' : (psl2zToPSL2R γ * g) • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      rw [mul_smul, hγinf]
    have hne : (psl2zToPSL2R γ * g) • ((0 : ℝ) : OnePoint ℝ) ≠ (∞ : OnePoint ℝ) := fun heq ↦
      OnePoint.coe_ne_infty (0 : ℝ)
        (MulAction.injective (psl2zToPSL2R γ * g) (heq.trans hinf'.symm))
    rw [isCusp_def] at h0'
    rcases h0' with hbot | ⟨r, hr⟩; · exact absurd hbot hne
    obtain ⟨a, s, has⟩ := TauCeti.UpperHalfPlane.exists_eq_upperRightHom_mul_dilation hinf'
    have har : a = (r : ℝ) := by
      have hev := congrArg (· • ((0 : ℝ) : OnePoint ℝ)) has
      rw [hr, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero,
        upperRightHom_smul_coe, zero_add] at hev
      exact (OnePoint.coe_injective hev).symm
    exact ⟨γ, hγ, r, s, by rwa [har] at has⟩
  · rintro ⟨γ, _, r, s, heq⟩
    have hg : g = psl2zToPSL2R γ⁻¹ * (upperRightHom (r : ℝ) * ↑(dilation s)) := by
      rw [← heq, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    simp only [hasBothEndsInCusp_def, hg, mul_smul, isCusp_psl2z_smul_iff,
      TauCeti.UpperHalfPlane.dilation_smul_zero, TauCeti.UpperHalfPlane.dilation_smul_infty,
      upperRightHom_smul_coe, upperRightHom_smul_infty, zero_add]
    exact ⟨isCusp_ratCast r, isCusp_infty⟩

/-- Every cusp-to-cusp geodesic on `ModularTorus` agrees up to a time shift with the projection of
a vertical geodesic over some `r : ℚ`. -/
theorem torusGeodesic_eq_of_hasBothEndsInCusp {g : PSL(2, ℝ)} (hg : HasBothEndsInCusp g) :
    ∃ (r : ℚ) (s : ℝ), ∀ t : ℝ,
      torusGeodesic g t = torusGeodesic (upperRightHom (r : ℝ)) (s + t) := by
  obtain ⟨γ, hγ, r, s, h⟩ := hasBothEndsInCusp_iff_exists_rat_mem_commutator.mp hg
  refine ⟨r, s, fun t ↦ ?_⟩
  rw [torusGeodesic_apply, torusGeodesic_apply, ← TauCeti.UpperHalfPlane.geodesicLine_mul_dilation,
    ← h, ← TauCeti.UpperHalfPlane.smul_geodesicLine, UpperHalfPlane.psl2zToPSL2R_smul,
    modularTorusProj_smul_of_mem_commutator_psl2z hγ]

/-- A geodesic `geodesicLine g` projects to a simple (non-self-intersecting) geodesic in
`ModularTorus` if every deck transformation in `[PSL(2, ℤ), PSL(2, ℤ)]` either stabilizes its
trace in `ℍ` or moves it disjointly from itself. This includes both simple closed geodesics and
simple cusp-to-cusp geodesics. -/
def IsSimpleTorusGeodesic (g : PSL(2, ℝ)) : Prop :=
  ∀ γ ∈ commutator PSL(2, ℤ),
    psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g) =
      Set.range (TauCeti.UpperHalfPlane.geodesicLine g) ∨
    Disjoint (psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g))
      (Set.range (TauCeti.UpperHalfPlane.geodesicLine g))

theorem isSimpleTorusGeodesic_def (g : PSL(2, ℝ)) :
    IsSimpleTorusGeodesic g ↔ ∀ γ ∈ commutator PSL(2, ℤ),
      psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g) =
        Set.range (TauCeti.UpperHalfPlane.geodesicLine g) ∨
      Disjoint (psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g))
        (Set.range (TauCeti.UpperHalfPlane.geodesicLine g)) := by rfl

private lemma eq_one_of_psl2z_fix_infty_and_real {γ : PSL(2, ℤ)} {r : ℝ}
    (hinf : psl2zToPSL2R γ • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ))
    (hr : psl2zToPSL2R γ • (r : OnePoint ℝ) = r) : γ = 1 := by
  induction γ using QuotientGroup.induction_on with | H M =>
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply,
    Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff] at hinf
  have hc : M 1 0 = 0 := by simpa [Matrix.SpecialLinearGroup.map_apply_coe] using hinf
  obtain ⟨n, hn⟩ := ModularGroup.exists_eq_T_zpow_of_c_eq_zero (g := M) hc
  have hM : (M : PSL(2, ℤ)) = (T : PSL(2, ℤ)) ^ n :=
    FaithfulSMul.eq_of_smul_eq_smul (α := ℍ) fun z ↦ by
      rw [UpperHalfPlane.pslMk_smul, hn z, ← UpperHalfPlane.pslMk_smul, QuotientGroup.mk_zpow]
  have hMn : (n : ℝ) = 0 := by
    rw [psl2zToPSL2R_mk, ← psl2zToPSL2R_mk M, hM, map_zpow,
      TauCeti.UpperHalfPlane.psl2zToPSL2R_T, ← AddChar.map_zsmul_eq_zpow, zsmul_one,
      upperRightHom_smul_coe] at hr
    linarith [OnePoint.coe_injective hr]
  rw [hM, Int.cast_eq_zero.mp hMn, zpow_zero]

/-- A cusp-to-cusp geodesic has trivial stabilizer in `[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem eq_one_of_smul_range_geodesicLine_eq_of_hasBothEndsInCusp {g : PSL(2, ℝ)}
    (hg : HasBothEndsInCusp g) {γ : PSL(2, ℤ)} (hγ : γ ∈ commutator PSL(2, ℤ))
    (hstab : psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g) =
      Set.range (TauCeti.UpperHalfPlane.geodesicLine g)) : γ = 1 := by
  obtain ⟨h, _, r, s, hgh⟩ := hasBothEndsInCusp_iff_exists_rat_mem_commutator.mp hg
  let γ' : PSL(2, ℤ) := h * γ * h⁻¹
  have hγ' : γ' ∈ commutator PSL(2, ℤ) :=
    (Subgroup.commutator_normal (⊤ : Subgroup PSL(2, ℤ)) ⊤).conj_mem γ hγ h
  let g' : PSL(2, ℝ) := psl2zToPSL2R h * g
  have hstab' : Set.range (TauCeti.UpperHalfPlane.geodesicLine (psl2zToPSL2R γ' * g')) =
      Set.range (TauCeti.UpperHalfPlane.geodesicLine g') := by
    dsimp only [γ', g']
    rw [← TauCeti.UpperHalfPlane.smul_range_geodesicLine,
      ← TauCeti.UpperHalfPlane.smul_range_geodesicLine,
      map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul, hstab]
  have h1 : g' • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    dsimp only [g']
    rw [hgh, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty, upperRightHom_smul_infty]
  have h0 : g' • ((0 : ℝ) : OnePoint ℝ) = (r : ℝ) := by
    dsimp only [g']
    rw [hgh, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero, upperRightHom_smul_coe, zero_add]
  obtain ⟨u, hu⟩ | ⟨u, hu⟩ :=
      TauCeti.UpperHalfPlane.exists_eq_mul_dilation_or_eq_mul_pslS_mul_dilation_of_range_eq hstab'
  · have hfix_inf : psl2zToPSL2R γ' • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      have h2 := congrArg (· • (∞ : OnePoint ℝ)) hu.symm
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty, h1] at h2
    have hfix_r : psl2zToPSL2R γ' • ((r : ℝ) : OnePoint ℝ) = (r : ℝ) := by
      have h2 := congrArg (· • ((0 : ℝ) : OnePoint ℝ)) hu.symm
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero, h0] at h2
    have heq1 : h * γ * h⁻¹ = 1 := eq_one_of_psl2z_fix_infty_and_real hfix_inf hfix_r
    rwa [mul_inv_eq_one, mul_eq_left] at heq1
  · exfalso
    have hid : (TauCeti.pslS * ↑(dilation u)) * (TauCeti.pslS * ↑(dilation u)) = 1 := by
      rw [show (TauCeti.pslS * ↑(dilation u)) * (TauCeti.pslS * ↑(dilation u)) =
          (TauCeti.pslS * ↑(dilation u) * TauCeti.pslS) * ↑(dilation u) by group,
        TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS, ← QuotientGroup.mk_mul,
        ← Matrix.SpecialLinearGroup.dilation_add, neg_add_cancel,
        Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one]
    have hu' : psl2zToPSL2R γ' * g' = g' * (TauCeti.pslS * ↑(dilation u))⁻¹ :=
      eq_mul_inv_of_mul_eq (by rw [← mul_assoc]; exact hu.symm)
    have hsq : psl2zToPSL2R (γ' ^ 2) = 1 := by
      have hsq_g : (psl2zToPSL2R γ') ^ 2 * g' = g' := by
        rw [sq, mul_assoc, hu', ← mul_assoc, hu', mul_assoc, ← mul_inv_rev, hid, inv_one, mul_one]
      rw [map_pow]; exact mul_eq_right.mp hsq_g
    have hγ'sq : γ' ^ 2 = 1 := psl2zToPSL2R_injective (hsq.trans (map_one _).symm)
    have hswap : psl2zToPSL2R γ' • ((r : ℝ) : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
      have h2 := congrArg (· • (∞ : OnePoint ℝ)) hu.symm
      rwa [mul_smul, mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty,
        TauCeti.UpperHalfPlane.pslS_smul_infty, h0, h1] at h2
    let M₀ := (commutatorSL2ZEquivPSL2Z.symm ⟨γ', hγ'⟩).1
    have hM₀_mem : M₀ ∈ commutator SL(2, ℤ) := (commutatorSL2ZEquivPSL2Z.symm ⟨γ', hγ'⟩).2
    have hM₀_coe : (M₀ : PSL(2, ℤ)) = γ' := coe_commutatorSL2ZEquivPSL2Z_symm_coe _
    have hM₀_sq : M₀ ^ 2 = 1 := by
      have hmem : M₀ ^ 2 ∈ commutator SL(2, ℤ) ⊓ Subgroup.center SL(2, ℤ) :=
        ⟨(commutator SL(2, ℤ)).pow_mem hM₀_mem 2,
          (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow, hM₀_coe, hγ'sq])⟩
      rwa [commutator_sl2z_inf_center, Subgroup.mem_bot] at hmem
    have hcM : M₀ 1 0 ≠ 0 := fun hc ↦ by
      have hinf : psl2zToPSL2R γ' • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
        rw [← hM₀_coe, psl2zToPSL2R_mk, sl2zToPSL2R_apply,
          (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff _).mpr (by simp [hc])]
      exact OnePoint.coe_ne_infty (r : ℝ)
        (MulAction.injective (psl2zToPSL2R γ') (hswap.trans hinf.symm))
    have hmul10 : (M₀ ^ 2 : SL(2, ℤ)) 1 0 = M₀ 1 0 * (M₀ 0 0 + M₀ 1 1) := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have htr : M₀ 0 0 + M₀ 1 1 = 0 :=
      (mul_eq_zero.mp (hmul10 ▸
        (by rw [hM₀_sq]; simp : (M₀ ^ 2 : SL(2, ℤ)) 1 0 = 0))).resolve_left hcM
    have hdet := M₀.det_coe; rw [Matrix.det_fin_two] at hdet
    have hmul00 : (M₀ ^ 2 : SL(2, ℤ)) 0 0 = M₀ 0 0 * M₀ 0 0 + M₀ 0 1 * M₀ 1 0 := by
      rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hm1 : (M₀ ^ 2 : SL(2, ℤ)) 0 0 = -1 := by
      rw [hmul00]; linear_combination -hdet + M₀ 0 0 * htr
    have hm1' : (M₀ ^ 2 : SL(2, ℤ)) 0 0 = 1 := by rw [hM₀_sq]; simp
    omega

/-- For a geodesic with both ends in the cusp, triviality of its `[PSL(2, ℤ), PSL(2, ℤ)]`-trace
stabilizer reduces `IsSimpleTorusGeodesic` to strict disjointness of all non-identity translates. -/
theorem isSimpleTorusGeodesic_iff_disjoint_of_hasBothEndsInCusp {g : PSL(2, ℝ)}
    (hg : HasBothEndsInCusp g) :
    IsSimpleTorusGeodesic g ↔ ∀ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 →
      Disjoint (psl2zToPSL2R γ • Set.range (TauCeti.UpperHalfPlane.geodesicLine g))
        (Set.range (TauCeti.UpperHalfPlane.geodesicLine g)) := by
  refine ⟨fun h γ hγ hne ↦ (h γ hγ).resolve_left fun hstab ↦
      hne (eq_one_of_smul_range_geodesicLine_eq_of_hasBothEndsInCusp hg hγ hstab),
    fun h γ hγ ↦ ?_⟩
  by_cases h1 : γ = 1
  · exact Or.inl (by rw [h1, map_one, one_smul])
  · exact Or.inr (h γ hγ h1)

/-- A cusp-to-cusp geodesic is simple on `ModularTorus` iff its parametrized projection
`torusGeodesic g : ℝ → ModularTorus` is injective. -/
theorem isSimpleTorusGeodesic_iff_injective_of_hasBothEndsInCusp {g : PSL(2, ℝ)}
    (hg : HasBothEndsInCusp g) :
    IsSimpleTorusGeodesic g ↔ Function.Injective (torusGeodesic g) := by
  rw [isSimpleTorusGeodesic_iff_disjoint_of_hasBothEndsInCusp hg]
  constructor
  · intro hdisj s t hst
    rw [torusGeodesic_apply, torusGeodesic_apply, modularTorusProj_eq_iff] at hst
    obtain ⟨γ, hγ, hsmul⟩ := hst
    have hγ1 : γ = 1 := by
      by_contra hne
      refine Set.disjoint_left.mp (hdisj γ hγ hne) ?_ ⟨t, rfl⟩
      rw [psl2zToPSL2R_smul_set, ← hsmul]; exact Set.smul_mem_smul_set ⟨s, rfl⟩
    rw [hγ1, one_smul] at hsmul
    exact TauCeti.UpperHalfPlane.geodesicLine_injective g hsmul
  · intro hinj γ hγ hne
    rw [Set.disjoint_left]
    rintro z ⟨_, ⟨s, rfl⟩, hzs⟩ ⟨t, hzt⟩
    dsimp only at hzs
    have hproj : torusGeodesic g s = torusGeodesic g t := by
      rw [torusGeodesic_apply, torusGeodesic_apply,
        ← modularTorusProj_smul_of_mem_commutator_psl2z hγ,
        ← UpperHalfPlane.psl2zToPSL2R_smul, hzs, hzt]
    obtain rfl := hinj hproj
    have hfix : γ • TauCeti.UpperHalfPlane.geodesicLine g s =
        TauCeti.UpperHalfPlane.geodesicLine g s := by
      rw [← UpperHalfPlane.psl2zToPSL2R_smul, hzs, hzt]
    exact hne (eq_one_of_mem_commutator_psl2z_of_smul_eq hγ hfix)

/-- Positive witness: the imaginary axis (`g = 1`) projects to a simple geodesic in
`ModularTorus`. -/
theorem isSimpleTorusGeodesic_one : IsSimpleTorusGeodesic (1 : PSL(2, ℝ)) := by
  rw [isSimpleTorusGeodesic_iff_disjoint_of_hasBothEndsInCusp hasBothEndsInCusp_one]
  intro γ hγ hne; rw [psl2zToPSL2R_smul_set]
  refine Disjoint.mono (Set.smul_set_mono ?_) ?_
      (disjoint_smul_openIdealQuadInfty_neg_one_zero_one γ hγ hne)
  all_goals
    intro z hz
    rw [TauCeti.UpperHalfPlane.range_geodesicLine_one, Set.mem_ofPred_eq] at hz
    rw [mem_openIdealQuadInfty_iff, normSq_coe_sub_mid z (-1) 0, normSq_coe_sub_mid z 0 1]
    exact ⟨by linarith, by linarith, by rw [hz]; nlinarith [z.im_pos],
      by rw [hz]; nlinarith [z.im_pos]⟩

/-- Negative witness: the vertical geodesic at `2 / 3` self-intersects in `ModularTorus` under
`[torusGenB]`, hence is not simple. -/
theorem not_isSimpleTorusGeodesic_upperRightHom_two_thirds :
    ¬ IsSimpleTorusGeodesic (upperRightHom (2 / 3 : ℝ)) := by
  intro hsimple
  have hcusp : HasBothEndsInCusp (upperRightHom (2 / 3 : ℝ)) := by
    refine ⟨?_, by rw [upperRightHom_smul_infty]; exact isCusp_infty⟩
    rw [upperRightHom_smul_coe, zero_add]
    simpa using isCusp_ratCast (2 / 3 : ℚ)
  have hdisj := (isSimpleTorusGeodesic_iff_disjoint_of_hasBothEndsInCusp hcusp).mp hsimple
    (torusGenB : PSL(2, ℤ)) coe_torusGenB_mem_commutator_psl2z coe_torusGenB_ne_one
  let y : ℝ := Real.sqrt (8 / 9)
  have hy_pos : 0 < y := Real.sqrt_pos.mpr (by norm_num)
  have hy_sq : y ^ 2 = 8 / 9 := Real.sq_sqrt (by norm_num)
  let w : ℍ := ⟨⟨2 / 3, y⟩, hy_pos⟩
  let z : ℍ := ⟨⟨2 / 3, y / 8⟩, div_pos hy_pos (by norm_num)⟩
  have hw_range : w ∈ Set.range
      (TauCeti.UpperHalfPlane.geodesicLine (upperRightHom (2 / 3 : ℝ))) := by
    rw [TauCeti.UpperHalfPlane.range_geodesicLine, Set.mem_smul_set_iff_inv_smul_mem,
      ← AddChar.map_neg_eq_inv, TauCeti.UpperHalfPlane.upperRightHom_smul, Set.mem_ofPred_eq]
    simp [w]
  have hz_range : z ∈ Set.range
      (TauCeti.UpperHalfPlane.geodesicLine (upperRightHom (2 / 3 : ℝ))) := by
    rw [TauCeti.UpperHalfPlane.range_geodesicLine, Set.mem_smul_set_iff_inv_smul_mem,
      ← AddChar.map_neg_eq_inv, TauCeti.UpperHalfPlane.upperRightHom_smul, Set.mem_ofPred_eq]
    simp [z]
  have hB_smul : torusGenB • w = z := by
    apply UpperHalfPlane.coe_injective; rw [UpperHalfPlane.specialLinearGroup_apply]
    have hw_coe : (w : ℂ) = 2 / 3 + (y : ℝ) * Complex.I := by apply Complex.ext <;> simp [w]
    have hz_coe : (z : ℂ) = 2 / 3 + (y / 8 : ℝ) * Complex.I := by apply Complex.ext <;> simp [z]
    simp only [torusGenB_zero_zero, torusGenB_zero_one, torusGenB_one_zero, torusGenB_one_one,
      eq_intCast, Int.cast_one, Int.cast_ofNat]
    rw [hw_coe, hz_coe]
    have hy_sqC : (y : ℂ) ^ 2 = 8 / 9 := by rw [← Complex.ofReal_pow, hy_sq]; push_cast; rfl
    rw [div_eq_iff (by intro h; have him := congrArg Complex.im h; simp [hy_pos.ne'] at him)]
    push_cast
    linear_combination ((1 / 8 : ℂ)) * hy_sqC + (-(1 / 8 : ℂ)) * (y : ℂ) ^ 2 * Complex.I_sq
  refine Set.disjoint_left.mp hdisj ?_ hz_range
  rw [psl2zToPSL2R_smul_set]; refine Set.mem_smul_set.mpr ⟨w, hw_range, ?_⟩
  rwa [UpperHalfPlane.pslMk_smul]

/-- A geodesic `geodesicLine g` projects to a closed geodesic in `ModularTorus` if
`torusGeodesic g` is periodic with some positive period `L > 0`. -/
def IsClosedTorusGeodesic (g : PSL(2, ℝ)) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, torusGeodesic g (t + L) = torusGeodesic g t

theorem isClosedTorusGeodesic_def (g : PSL(2, ℝ)) :
    IsClosedTorusGeodesic g ↔
      ∃ L : ℝ, 0 < L ∧ ∀ t : ℝ, torusGeodesic g (t + L) = torusGeodesic g t := by rfl

/-- Characterization of closed geodesics on `ModularTorus` via hyperbolic deck transformations
in `[PSL(2, ℤ), PSL(2, ℤ)]`. -/
theorem isClosedTorusGeodesic_iff_exists_period {g : PSL(2, ℝ)} :
    IsClosedTorusGeodesic g ↔
      ∃ γ ∈ commutator PSL(2, ℤ), γ ≠ 1 ∧ ∃ L : ℝ, 0 < L ∧
        psl2zToPSL2R γ * g = g * ↑(dilation L) := by
  constructor
  · rintro ⟨L, hL, hper⟩
    let E : commutator PSL(2, ℤ) → Set ℝ :=
      fun γ ↦ {t : ℝ | psl2zToPSL2R γ.1 • TauCeti.UpperHalfPlane.geodesicLine g t =
        TauCeti.UpperHalfPlane.geodesicLine g (t + L)}
    have hclosed : ∀ γ : commutator PSL(2, ℤ), IsClosed (E γ) := fun γ ↦
      isClosed_eq
        ((continuous_const_smul (psl2zToPSL2R γ.1)).comp
          (TauCeti.UpperHalfPlane.isometry_geodesicLine g).continuous)
        ((TauCeti.UpperHalfPlane.isometry_geodesicLine g).continuous.comp
          (continuous_id.add continuous_const))
    have huniv : (⋃ γ : commutator PSL(2, ℤ), E γ) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun t ↦ by
        obtain ⟨γ, hγ, hsmul⟩ := modularTorusProj_eq_iff.mp (hper t).symm
        refine Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, ?_⟩
        change psl2zToPSL2R γ • TauCeti.UpperHalfPlane.geodesicLine g t =
          TauCeti.UpperHalfPlane.geodesicLine g (t + L)
        rwa [UpperHalfPlane.psl2zToPSL2R_smul]
    obtain ⟨t₀, ht₀⟩ := (dense_iUnion_interior_of_closed hclosed huniv).nonempty
    obtain ⟨⟨γ, hγ⟩, ht₀γ⟩ := Set.mem_iUnion.mp ht₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior t₀ ht₀γ
    let t₁ : ℝ := t₀ + δ / 2
    have ht₀_mem : t₀ ∈ E ⟨γ, hγ⟩ := interior_subset ht₀γ
    have ht₁_mem : t₁ ∈ E ⟨γ, hγ⟩ := interior_subset (hball (by
      rw [Metric.mem_ball, Real.dist_eq]; simp [t₁, abs_of_pos (half_pos hδ), half_lt_self hδ]))
    have hfrom1 : TauCeti.UpperHalfPlane.IsGeodesicFromTo (psl2zToPSL2R γ * g)
        (.inl (TauCeti.UpperHalfPlane.geodesicLine g (t₀ + L)))
        (.inl (TauCeti.UpperHalfPlane.geodesicLine g (t₁ + L))) :=
      TauCeti.UpperHalfPlane.isGeodesicFromTo_inl_inl.mpr
        ⟨t₀, t₁, by simp [t₁, half_pos hδ],
          by rw [← TauCeti.UpperHalfPlane.smul_geodesicLine]; exact ht₀_mem,
          by rw [← TauCeti.UpperHalfPlane.smul_geodesicLine]; exact ht₁_mem⟩
    have hfrom2 : TauCeti.UpperHalfPlane.IsGeodesicFromTo (g * ↑(dilation L))
        (.inl (TauCeti.UpperHalfPlane.geodesicLine g (t₀ + L)))
        (.inl (TauCeti.UpperHalfPlane.geodesicLine g (t₁ + L))) :=
      TauCeti.UpperHalfPlane.isGeodesicFromTo_inl_inl.mpr
        ⟨t₀, t₁, by simp [t₁, half_pos hδ],
          by rw [TauCeti.UpperHalfPlane.geodesicLine_mul_dilation, add_comm L t₀],
          by rw [TauCeti.UpperHalfPlane.geodesicLine_mul_dilation, add_comm L t₁]⟩
    obtain ⟨s, hs⟩ := hfrom2.exists_eq_mul_dilation hfrom1
    have hs0 : s = 0 := by
      have hev := congrArg (fun k : PSL(2, ℝ) ↦ TauCeti.UpperHalfPlane.geodesicLine k t₀) hs
      rw [← TauCeti.UpperHalfPlane.smul_geodesicLine,
        TauCeti.UpperHalfPlane.geodesicLine_mul_dilation,
        TauCeti.UpperHalfPlane.geodesicLine_mul_dilation] at hev
      change psl2zToPSL2R γ • TauCeti.UpperHalfPlane.geodesicLine g t₀ =
        TauCeti.UpperHalfPlane.geodesicLine g (L + (s + t₀)) at hev
      rw [ht₀_mem] at hev; linarith [TauCeti.UpperHalfPlane.geodesicLine_injective g hev]
    rw [hs0, Matrix.SpecialLinearGroup.dilation_zero, QuotientGroup.mk_one, mul_one] at hs
    have hγne : γ ≠ 1 := by
      rintro rfl; rw [map_one, one_mul, eq_comm, mul_eq_left] at hs
      have h0 := congrArg (· • ((1 : ℝ) : OnePoint ℝ)) hs
      rw [one_smul, TauCeti.UpperHalfPlane.dilation_smul_coe, mul_one] at h0
      linarith [Real.log_exp L, congrArg Real.log (OnePoint.coe_injective h0), Real.log_one]
    exact ⟨γ, hγ, hγne, L, hL, hs⟩
  · rintro ⟨γ, hγ, -, L, hL, hconj⟩
    refine ⟨L, hL, fun t ↦ ?_⟩
    rw [torusGeodesic_apply, torusGeodesic_apply, add_comm t L,
      ← TauCeti.UpperHalfPlane.geodesicLine_mul_dilation, ← hconj,
      ← TauCeti.UpperHalfPlane.smul_geodesicLine, UpperHalfPlane.psl2zToPSL2R_smul]
    exact modularTorusProj_smul_of_mem_commutator_psl2z hγ _

private lemma not_isCusp_endpoint_of_isClosedTorusGeodesic {g : PSL(2, ℝ)}
    (hg : IsClosedTorusGeodesic g) {ξ : OnePoint ℝ} (hξ : isCusp ξ)
    (hfix_ξ : ∀ γ ∈ commutator PSL(2, ℤ), ∀ L : ℝ,
      psl2zToPSL2R γ * g = g * ↑(dilation L) → psl2zToPSL2R γ • ξ = ξ)
    {η : OnePoint ℝ} (hη_ne : η ≠ ξ)
    (hfix_η : ∀ γ ∈ commutator PSL(2, ℤ), ∀ L : ℝ,
      psl2zToPSL2R γ * g = g * ↑(dilation L) → psl2zToPSL2R γ • η = η) : False := by
  obtain ⟨γ, hγ, hγne, L, _, hconj⟩ := isClosedTorusGeodesic_iff_exists_period.mp hg
  obtain ⟨h, -, hξ_eq⟩ := isCusp_iff_exists_commutator_psl2z_smul_infty.mp hξ
  let γ' : PSL(2, ℤ) := h⁻¹ * γ * h
  have hγ'ne : γ' ≠ 1 := fun h1 ↦ hγne (by
    have := congrArg (fun x ↦ h * x * h⁻¹) h1; simpa [γ', mul_assoc] using this)
  have hfix_inf : psl2zToPSL2R γ' • (∞ : OnePoint ℝ) = (∞ : OnePoint ℝ) := by
    simp only [γ', map_mul, map_inv, mul_smul]
    rw [hξ_eq, hfix_ξ γ hγ L hconj, ← hξ_eq, inv_smul_smul]
  have hη'_ne : ((psl2zToPSL2R h)⁻¹ • η) ≠ (∞ : OnePoint ℝ) := fun h1 ↦ hη_ne (by
    rw [← hξ_eq, ← inv_smul_eq_iff]; exact h1)
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.mp hη'_ne
  have hfix_x : psl2zToPSL2R γ' • ((x : ℝ) : OnePoint ℝ) = x := by
    rw [hx]; simp only [γ', map_mul, map_inv, mul_smul]
    rw [smul_inv_smul, hfix_η γ hγ L hconj]
  exact hγ'ne (eq_one_of_psl2z_fix_infty_and_real hfix_inf hfix_x)

/-- Neither endpoint of a closed geodesic on `ModularTorus` is a rational cusp (`g • 0` case). -/
theorem not_isCusp_zero_of_isClosedTorusGeodesic {g : PSL(2, ℝ)} (hg : IsClosedTorusGeodesic g) :
    ¬ isCusp (g • ((0 : ℝ) : OnePoint ℝ)) := fun h0 ↦
  not_isCusp_endpoint_of_isClosedTorusGeodesic hg h0
    (fun γ _ L h ↦ by
      have h1 := congrArg (· • ((0 : ℝ) : OnePoint ℝ)) h
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero] at h1)
    (fun h ↦ OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective g h.symm))
    (fun γ _ L h ↦ by
      have h1 := congrArg (· • (∞ : OnePoint ℝ)) h
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty] at h1)

/-- Neither endpoint of a closed geodesic on `ModularTorus` is a rational cusp (`g • ∞` case). -/
theorem not_isCusp_infty_of_isClosedTorusGeodesic {g : PSL(2, ℝ)} (hg : IsClosedTorusGeodesic g) :
    ¬ isCusp (g • (∞ : OnePoint ℝ)) := fun hinf ↦
  not_isCusp_endpoint_of_isClosedTorusGeodesic hg hinf
    (fun γ _ L h ↦ by
      have h1 := congrArg (· • (∞ : OnePoint ℝ)) h
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_infty] at h1)
    (fun h ↦ OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective g h))
    (fun γ _ L h ↦ by
      have h1 := congrArg (· • ((0 : ℝ) : OnePoint ℝ)) h
      rwa [mul_smul, mul_smul, TauCeti.UpperHalfPlane.dilation_smul_zero] at h1)

/-- No closed geodesic on `ModularTorus` has both ends in the cusp. -/
theorem not_hasBothEndsInCusp_of_isClosedTorusGeodesic {g : PSL(2, ℝ)}
    (hg : IsClosedTorusGeodesic g) : ¬ HasBothEndsInCusp g := fun hcusp ↦
  not_isCusp_infty_of_isClosedTorusGeodesic hg hcusp.2

/-- Positive witness: `[torusGenA]` produces a closed geodesic in `ModularTorus`. -/
theorem exists_isClosedTorusGeodesic : ∃ g : PSL(2, ℝ), IsClosedTorusGeodesic g := by
  let A_R : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) torusGenA
  have htr : 2 < |(A_R : Matrix (Fin 2) (Fin 2) ℝ).trace| := by
    rw [show (A_R : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 by
      rw [Matrix.trace_fin_two]; simp [A_R, Matrix.SpecialLinearGroup.map_apply_coe]; norm_num]
    norm_num
  obtain ⟨g, s, hs, hconj⟩ :=
    TauCeti.UpperHalfPlane.exists_eq_conj_dilation_of_two_lt_abs_trace htr
  have hA_eq : psl2zToPSL2R (torusGenA : PSL(2, ℤ)) = (A_R : PSL(2, ℝ)) := by
    rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply]
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · refine ⟨g * TauCeti.pslS, isClosedTorusGeodesic_iff_exists_period.mpr
      ⟨(torusGenA : PSL(2, ℤ)), coe_torusGenA_mem_commutator_psl2z, coe_torusGenA_ne_one, -s,
        neg_pos.mpr hsneg, ?_⟩⟩
    rw [hA_eq, hconj]
    calc (g * ↑(dilation s) * g⁻¹) * (g * TauCeti.pslS)
        = g * (TauCeti.pslS * TauCeti.pslS) * ↑(dilation s) * TauCeti.pslS := by
            rw [TauCeti.pslS_mul_self]; group
      _ = (g * TauCeti.pslS) * (TauCeti.pslS * ↑(dilation s) * TauCeti.pslS) := by group
      _ = (g * TauCeti.pslS) * ↑(dilation (-s)) := by
            rw [TauCeti.UpperHalfPlane.pslS_mul_dilation_mul_pslS]
  · exact ⟨g, isClosedTorusGeodesic_iff_exists_period.mpr
      ⟨(torusGenA : PSL(2, ℤ)), coe_torusGenA_mem_commutator_psl2z, coe_torusGenA_ne_one, s,
        hspos, by rw [hA_eq, hconj]; group⟩⟩

/-- Negative witness: the imaginary axis (`g = 1`) is not a closed geodesic in `ModularTorus`. -/
theorem not_isClosedTorusGeodesic_one : ¬ IsClosedTorusGeodesic (1 : PSL(2, ℝ)) := fun h ↦
  not_isCusp_infty_of_isClosedTorusGeodesic h (by simp)

end ModularGroup

end
