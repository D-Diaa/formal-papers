module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.VoronoiComparison

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sets.VietorisTopology

/-!
# Schmidt's Spherical Brunn--Minkowski and Isoperimetric Inequalities

This module develops spherical thickenings on unit spheres `Metric.sphere (0 : E) 1` and proves
fundamental metric-measure inequalities on `S² ⊆ EuclideanSpace ℝ (Fin 3)` under standard Lean
axioms:

1. **Spherical thickening** (`PaperLib.InnerProductGeometry.sphericalThickening`): closed geodesic
   `ε`-neighborhoods with inclusion, monotonicity, closedness, and Borel measurability in arbitrary
   real inner product spaces.
2. **Spherical crescent bound**
   (`PaperLib.InnerProductGeometry.toSphere_volume_closedSphericalCap_sdiff_le`): via polar
   disintegration along a common orthogonal pole,
   `closedSphericalCap y (cos ε) \ closedSphericalCap x (cos ε)` has area at most
   `2 * sin ε * sphericalDist x y`.
3. **Schmidt's spherical Brunn--Minkowski inequality**
   (`PaperLib.InnerProductGeometry.toSphere_volume_sphericalThickening_ge`): via two-point
   reflection polarization and Vietoris compactness on `NonemptyCompacts S²`, every closed
   `K ⊆ S²` with area `2π (1 - cos r)` has `ε`-thickening of area at least
   `2π (1 - cos (r + ε))`.
4. **Lipschitz curve tube bound and nullity**
   (`PaperLib.InnerProductGeometry.toSphere_volume_sphericalThickening_curve_le`,
   `PaperLib.InnerProductGeometry.toSphere_volume_lipschitz_curve_eq_zero`): a closed 1-Lipschitz
   spherical curve of length `L` has `ε`-tube area at most `2 L sin ε + 2π (1 - cos ε)` and
   surface area `0`.
5. **Spherical isoperimetric inequality**
   (`PaperLib.InnerProductGeometry.spherical_isoperimetric_ineq_of_frontier_subset_lipschitz`):
   every open `D ⊆ S²` whose frontier is covered by a closed 1-Lipschitz curve of length `L`
   satisfies `4π A - A² ≤ L²`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace ENNReal Topology
open MeasureTheory Metric Set Filter

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

/-! ### Part 1: Spherical Thickening -/

section SphericalThickening

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The closed geodesic `ε`-thickening of a subset `K` of the unit sphere `Metric.sphere (0 : E) 1`,
consisting of all unit vectors at intrinsic spherical distance at most `ε` from `K`. -/
def sphericalThickening (K : Set (Metric.sphere (0 : E) 1)) (ε : ℝ) :
    Set (Metric.sphere (0 : E) 1) :=
  {x | ∃ y ∈ K, Metric.sphericalDist x y ≤ ε}

/-- Definitional unfolding of `sphericalThickening`. -/
theorem sphericalThickening_def (K : Set (Metric.sphere (0 : E) 1)) (ε : ℝ) :
    sphericalThickening K ε = {x | ∃ y ∈ K, Metric.sphericalDist x y ≤ ε} := by rfl

/-- Membership characterization for `sphericalThickening`. -/
@[grind =]
theorem mem_sphericalThickening_iff {K : Set (Metric.sphere (0 : E) 1)} {ε : ℝ}
    {x : Metric.sphere (0 : E) 1} :
    x ∈ sphericalThickening K ε ↔ ∃ y ∈ K, Metric.sphericalDist x y ≤ ε := by rfl

/-- Any subset of the unit sphere is contained in its `ε`-thickening for `0 ≤ ε`. -/
theorem subset_sphericalThickening {K : Set (Metric.sphere (0 : E) 1)} {ε : ℝ} (hε : 0 ≤ ε) :
    K ⊆ sphericalThickening K ε := fun x hx ↦
  ⟨x, hx, by rw [Metric.sphericalDist_self]; exact hε⟩

/-- Monotonicity of `sphericalThickening` in both the set and the radius. -/
theorem sphericalThickening_mono {K₁ K₂ : Set (Metric.sphere (0 : E) 1)} {ε₁ ε₂ : ℝ}
    (hK : K₁ ⊆ K₂) (hε : ε₁ ≤ ε₂) :
    sphericalThickening K₁ ε₁ ⊆ sphericalThickening K₂ ε₂ :=
  fun _ ⟨y, hy, hxy⟩ ↦ ⟨y, hK hy, hxy.trans hε⟩

/-- The `ε`-thickening of a compact subset of the unit sphere is closed. -/
theorem isClosed_sphericalThickening_of_isCompact {K : Set (Metric.sphere (0 : E) 1)}
    (hK : IsCompact K) (ε : ℝ) :
    IsClosed (sphericalThickening K ε) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : Set (Metric.sphere (0 : E) 1 × K) := {p | Metric.sphericalDist p.1 p.2.1 ≤ ε}
  have hF_closed : IsClosed F := isClosed_le (Metric.continuous_sphericalDist.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have himg : Prod.fst '' F = sphericalThickening K ε := by
    ext x; exact ⟨fun ⟨⟨_, ⟨y, hy⟩⟩, hle, h⟩ ↦ h ▸ ⟨y, hy, hle⟩,
      fun ⟨y, hy, hle⟩ ↦ ⟨⟨x, ⟨y, hy⟩⟩, hle, rfl⟩⟩
  rw [← himg]; exact isClosedMap_fst_of_compactSpace F hF_closed

/-- The `ε`-thickening of a compact subset of the unit sphere is Borel measurable. -/
theorem measurableSet_sphericalThickening_of_isCompact [MeasurableSpace E] [BorelSpace E]
    {K : Set (Metric.sphere (0 : E) 1)} (hK : IsCompact K) (ε : ℝ) :
    MeasurableSet (sphericalThickening K ε) :=
  (isClosed_sphericalThickening_of_isCompact hK ε).measurableSet

private def openSphericalThickening (K : Set (sphere (0 : E) 1)) (ε : ℝ) : Set (sphere (0 : E) 1) :=
  {x | ∃ y ∈ K, sphericalDist x y < ε}

private lemma isOpen_openSphericalThickening (K : Set (sphere (0 : E) 1)) (ε : ℝ) :
    IsOpen (openSphericalThickening K ε) := by
  rw [show openSphericalThickening K ε = ⋃ y ∈ K, {x : sphere (0 : E) 1 | sphericalDist x y < ε} by
    ext x; simp [openSphericalThickening]]
  exact isOpen_biUnion fun _ _ ↦ isOpen_lt
    (continuous_sphericalDist.comp (continuous_id.prodMk continuous_const)) continuous_const

private lemma openSphericalThickening_subset_sphericalThickening
    (K : Set (sphere (0 : E) 1)) (ε : ℝ) :
    openSphericalThickening K ε ⊆ sphericalThickening K ε := fun _ ⟨y, hy, hlt⟩ ↦ ⟨y, hy, hlt.le⟩

private lemma sphericalDist_le_iff_mem_closedCap (a x : sphere (0 : E) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) :
    sphericalDist x a ≤ δ ↔ x ∈ closedSphericalCap (a : E) (Real.cos δ) := by
  rw [mem_closedSphericalCap]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Real.strictAntiOn_cos.antitoneOn
      ⟨sphericalDist_nonneg x a, sphericalDist_le_pi x a⟩ ⟨hδ0, hδpi⟩ h
    rwa [cos_sphericalDist] at h1
  · rw [sphericalDist_def]; have := Real.arccos_le_arccos h; rwa [Real.arccos_cos hδ0 hδpi] at this

private lemma sphericalDist_lt_iff_mem_openCap (a x : sphere (0 : E) 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi) :
    sphericalDist x a < δ ↔ x ∈ openSphericalCap (a : E) (Real.cos δ) := by
  rw [mem_openSphericalCap]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := Real.strictAntiOn_cos
      ⟨sphericalDist_nonneg x a, sphericalDist_le_pi x a⟩ ⟨hδ0, hδpi⟩ h
    rwa [cos_sphericalDist] at h1
  · refine lt_of_le_of_ne ((sphericalDist_le_iff_mem_closedCap a x hδ0 hδpi).2
      (mem_closedSphericalCap.mpr h.le)) fun heq ↦ ?_
    have hcos := congrArg Real.cos heq; rw [cos_sphericalDist] at hcos; linarith

private lemma dist_le_sphericalDist (x y : sphere (0 : E) 1) : dist x y ≤ sphericalDist x y := by
  have hsq : dist x y ^ 2 = 2 * (1 - Real.cos (sphericalDist x y)) := by
    rw [cos_sphericalDist]; exact dist_sq_unitSphere_eq x y
  have hsin : 1 - Real.cos (sphericalDist x y) = 2 * Real.sin (sphericalDist x y / 2) ^ 2 := by
    have := Real.cos_two_mul (sphericalDist x y / 2)
    rw [show 2 * (sphericalDist x y / 2) = sphericalDist x y by ring] at this
    nlinarith [Real.sin_sq_add_cos_sq (sphericalDist x y / 2)]
  have hd0 := sphericalDist_nonneg x y
  have hsin_nn : 0 ≤ Real.sin (sphericalDist x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [sphericalDist_le_pi x y])
  have hdist_eq : dist x y = 2 * Real.sin (sphericalDist x y / 2) := by
    have : dist x y ^ 2 = (2 * Real.sin (sphericalDist x y / 2)) ^ 2 := by rw [hsq, hsin]; ring
    nlinarith [dist_nonneg (x := x) (y := y)]
  rw [hdist_eq]; linarith [Real.sin_le (by linarith : 0 ≤ sphericalDist x y / 2)]

end SphericalThickening

/-! ### Part 2: Polar Coordinates, Cap Areas, and the Crescent Area Bound -/

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S2 := sphere (0 : E3) 1

private abbrev σ : Measure S2 := (volume : Measure E3).toSphere

private lemma toSphere_univ_finrank_one {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] (hL : Module.finrank ℝ L = 1) :
    (volume : Measure L).toSphere univ = 2 := by
  rw [TauCeti.toSphere_volume_apply_univ, hL]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [show 2 * Real.pi ^ (((1 : ℕ) : ℝ) / 2) / Real.Gamma (((1 : ℕ) : ℝ) / 2) = 2 by
    rw [Nat.cast_one, Real.Gamma_one_half_eq, Real.rpow_div_two_eq_sqrt _ Real.pi_pos.le,
      Real.rpow_one, mul_div_assoc, div_self hsqrt, mul_one]]; norm_num

private lemma toSphere_univ_finrank_two {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (hW : Module.finrank ℝ W = 2) :
    (volume : Measure W).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
  rw [TauCeti.toSphere_volume_apply_univ, hW]; simp [Real.Gamma_one]

private lemma lintegral_finrank_one {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (hL : Module.finrank ℝ L = 1) (u : sphere (0 : L) 1) (f : sphere (0 : L) 1 → ℝ≥0∞) :
    ∫⁻ θ : sphere (0 : L) 1, f θ ∂(volume : Measure L).toSphere = f u + f (-u) := by
  have hu0 : (u : L) ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
  have huniv : (univ : Set (sphere (0 : L) 1)) = {u, -u} := by
    ext v; simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    have hspan : Submodule.span ℝ {(u : L)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0, hL])
    rcases Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : (v : L) ∈ _) with ⟨c, hc⟩
    have hcabs : |c| = 1 := by
      have h1 := mem_sphere_zero_iff_norm.mp v.2
      rwa [← hc, norm_smul, Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp u.2, mul_one] at h1
    rcases eq_or_eq_neg_of_abs_eq hcabs with rfl | rfl
    · exact Or.inl (Subtype.ext (by simp [← hc]))
    · exact Or.inr (Subtype.ext (by simp [← hc]))
  have hne : u ≠ -u := fun h ↦ by
    have h2 : (2 : ℝ) • (u : L) = 0 := by
      rw [two_smul]; nth_rw 1 [congrArg Subtype.val h]; exact neg_add_cancel _
    exact hu0 ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  have hneg : (volume : Measure L).toSphere {-u} = (volume : Measure L).toSphere {u} := by
    rw [show ({-u} : Set _) = (fun x : sphere (0 : L) 1 ↦ -x) '' {u} by ext x; simp,
      toSphere_volume_image_neg]
  have hdisj : Disjoint ({u} : Set (sphere (0 : L) 1)) {-u} := disjoint_singleton.mpr hne
  have hsum : (volume : Measure L).toSphere {u} + (volume : Measure L).toSphere {-u} = 2 := by
    rw [← measure_union hdisj (measurableSet_singleton _),
      show ({u} : Set _) ∪ {-u} = univ from huniv.symm, toSphere_univ_finrank_one hL]
  have hmu : (volume : Measure L).toSphere {u} = 1 := by
    rw [hneg] at hsum
    have hnt : (volume : Measure L).toSphere {u} ≠ ⊤ :=
      ne_top_of_le_ne_top (by norm_num) (le_self_add.trans hsum.le)
    have hr := congrArg ENNReal.toReal hsum; rw [ENNReal.toReal_add hnt hnt] at hr
    rw [← ENNReal.ofReal_toReal hnt,
      show ((volume : Measure L).toSphere {u}).toReal = 1 by norm_num at hr; linarith]; norm_num
  have hsplit : ∫⁻ θ : sphere (0 : L) 1, f θ ∂(volume : Measure L).toSphere =
      (∫⁻ θ in ({u} : Set _), f θ ∂(volume : Measure L).toSphere) +
      (∫⁻ θ in ({-u} : Set _), f θ ∂(volume : Measure L).toSphere) := by
    rw [← lintegral_union (measurableSet_singleton _) hdisj,
      show ({u} : Set _) ∪ {-u} = univ from huniv.symm, Measure.restrict_univ]
  rw [hsplit, Measure.restrict_singleton, Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, hneg, hmu, one_smul, one_smul]

private lemma toSphere_closedCap_sdiff_finrank_two {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (hW : Module.finrank ℝ W = 2) (x y : sphere (0 : W) 1) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (volume : Measure W).toSphere
      (closedSphericalCap (y : W) c \ closedSphericalCap (x : W) c) ≤
      ENNReal.ofReal (sphericalDist x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  set d : ℝ := sphericalDist x y; set α : ℝ := Real.arccos c
  have hd0 : 0 < d := lt_of_le_of_ne (sphericalDist_nonneg x y)
    (Ne.symm (mt (sphericalDist_eq_zero_iff x y).mp hxy))
  have hdpi := sphericalDist_le_pi x y
  have hα0 := Real.arccos_nonneg c; have hαpi2 := Real.arccos_lt_pi_div_two.mpr hc0
  have hcosα : Real.cos α = c := Real.cos_arccos (by linarith) hc1
  have hfin1 : Module.finrank ℝ (ℝ ∙ (x : W))ᗮ = 1 := by
    have hx0 : (x : W) ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp x.2; simp [h0] at this
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (x : W))
    rw [finrank_span_singleton hx0, hW] at this; omega
  have : Nontrivial (ℝ ∙ (x : W))ᗮ :=
    Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ (ℝ ∙ (x : W))ᗮ)
  obtain ⟨v0, hv0⟩ := exists_ne (0 : (ℝ ∙ (x : W))ᗮ)
  let u0 : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1 := ⟨‖v0‖⁻¹ • v0, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩
  let u : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1 :=
    if 0 ≤ ⟪(y : W), ((u0 : (ℝ ∙ (x : W))ᗮ) : W)⟫ then u0 else -u0
  have hyu_nn : 0 ≤ ⟪(y : W), ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ := by
    dsimp only [u]; split_ifs with h
    · exact h
    · rw [show (((-u0 : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1) : (ℝ ∙ (x : W))ᗮ) : W) =
        -((u0 : (ℝ ∙ (x : W))ᗮ) : W) from rfl, inner_neg_right]; linarith
  have hxu : ⟪(x : W), ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp u.1.2
  have hu1 : ‖((u : (ℝ ∙ (x : W))ᗮ) : W)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hy_eq : (y : W) = Real.cos d • (x : W) + Real.sin d • ((u : (ℝ ∙ (x : W))ᗮ) : W) := by
    set w : W := (y : W) - Real.cos d • (x : W)
    have hxy' : ⟪(x : W), (y : W)⟫ = Real.cos d := (cos_sphericalDist x y).symm
    have hw_orth : w ∈ (ℝ ∙ (x : W))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; dsimp only [w]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp x.2, one_pow, mul_one, hxy', sub_self]
    have hu0' : (u : (ℝ ∙ (x : W))ᗮ) ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp u.2; simp [h0] at this
    have hspan : Submodule.span ℝ {(u : (ℝ ∙ (x : W))ᗮ)} = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hu0', hfin1])
    rcases Submodule.mem_span_singleton.mp
      (hspan ▸ Submodule.mem_top : (⟨w, hw_orth⟩ : (ℝ ∙ (x : W))ᗮ) ∈ _) with ⟨lam, hlam⟩
    have hlam_val : w = lam • ((u : (ℝ ∙ (x : W))ᗮ) : W) := by
      simpa using (congrArg Subtype.val hlam).symm
    have hlam_eq : lam = ⟪(y : W), ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ := by
      have h1 : ⟪w, ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ = lam := by
        rw [hlam_val, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
      have h2 : ⟪w, ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ = ⟪(y : W), ((u : (ℝ ∙ (x : W))ᗮ) : W)⟫ := by
        dsimp only [w]; rw [inner_sub_left, real_inner_smul_left, hxu, mul_zero, sub_zero]
      linarith
    have hlam_sq : lam ^ 2 = Real.sin d ^ 2 := by
      have hnw : ‖w‖ ^ 2 = lam ^ 2 := by
        rw [hlam_val, norm_smul, Real.norm_eq_abs, hu1, mul_one, sq_abs]
      have hnw2 : ‖w‖ ^ 2 = 1 - Real.cos d ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; dsimp only [w]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
          real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2,
          real_inner_comm (x : W) (y : W), hxy']; ring
      linarith [Real.sin_sq_add_cos_sq d]
    rw [show lam = Real.sin d by
      nlinarith [hlam_eq ▸ hyu_nn, Real.sin_nonneg_of_nonneg_of_le_pi hd0.le hdpi]] at hlam_val
    exact eq_add_of_sub_eq' hlam_val
  set S : Set (sphere (0 : W) 1) := closedSphericalCap (y : W) c \ closedSphericalCap (x : W) c
  have hS_meas : MeasurableSet S := (isClosed_closedSphericalCap _ _).measurableSet.diff
    (isClosed_closedSphericalCap _ _).measurableSet
  have hpolar : (volume : Measure W).toSphere S =
      ∫⁻ θ : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1,
        (∫⁻ s in Ioo (0 : ℝ) Real.pi, S.indicator 1 (polarSphere x (θ, s)))
        ∂(volume : Measure (ℝ ∙ (x : W))ᗮ).toSphere := by
    have h1 := lintegral_toSphere_eq_lintegral_polar (hd := by omega) x
      (f := S.indicator 1) (measurable_const.indicator hS_meas)
    rw [lintegral_indicator_one hS_meas] at h1; rw [h1]
    exact lintegral_congr fun _ ↦ setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by simp [hW]
  rw [hpolar, lintegral_finrank_one hfin1 u]
  have hux : ⟪((u : (ℝ ∙ (x : W))ᗮ) : W), (x : W)⟫ = 0 := by rw [real_inner_comm]; exact hxu
  have hslice_eq : ∀ θ : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1,
      ∫⁻ s in Ioo (0 : ℝ) Real.pi, S.indicator 1 (polarSphere x (θ, s)) =
        volume {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (θ, s) ∈ S} := fun θ ↦ by
    have hm : MeasurableSet ((fun s ↦ polarSphere x (θ, s)) ⁻¹' S) := hS_meas.preimage
      ((continuous_polarSphere x).comp (continuous_const.prodMk continuous_id)).measurable
    calc ∫⁻ s in Ioo (0 : ℝ) Real.pi, S.indicator 1 (polarSphere x (θ, s))
        = ∫⁻ s in Ioo (0 : ℝ) Real.pi, ((fun s ↦ polarSphere x (θ, s)) ⁻¹' S).indicator 1 s :=
          setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
            by_cases h : polarSphere x (θ, s) ∈ S <;> simp [h]
      _ = volume {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (θ, s) ∈ S} := by
          rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]; rfl
  rw [hslice_eq u, hslice_eq (-u)]
  have hα_lt : ∀ s ∈ Ioo (0 : ℝ) Real.pi, Real.cos s < c → α < s := fun s ⟨hs0, hspi⟩ hlt ↦ by
    by_contra hle; push Not at hle
    linarith [Real.strictAntiOn_cos.antitoneOn ⟨hs0.le, hspi.le⟩ ⟨hα0, by linarith⟩ hle]
  have hsub_pos : {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (u, s) ∈ S} ⊆
      Icc α (d + α) ∩ Ioo (0 : ℝ) Real.pi := by
    rintro s ⟨hs, hy_in, hx_out⟩
    rw [mem_closedSphericalCap] at hy_in hx_out; push Not at hx_out
    rw [inner_polarSphere_self] at hx_out
    have hinner_y : ⟪(polarSphere x (u, s) : W), (y : W)⟫ = Real.cos (s - d) := by
      rw [coe_polarSphere, hy_eq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, hu1, hxu, hux,
        one_pow, mul_one, mul_zero, add_zero, zero_add]; rw [Real.cos_sub]; ring
    rw [hinner_y] at hy_in
    have habs_le : |s - d| ≤ α := by
      by_contra hgt; push Not at hgt
      have h1 := Real.strictAntiOn_cos ⟨hα0, by linarith⟩
        ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩ hgt
      rw [Real.cos_abs] at h1; linarith
    exact ⟨⟨(hα_lt s hs hx_out).le, by linarith [(abs_le.mp habs_le).2]⟩, hs⟩
  have hsub_neg : {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (-u, s) ∈ S} ⊆
      (fun s ↦ 2 * Real.pi - s) ⁻¹' (Icc α (d + α) ∩ Ioo Real.pi (2 * Real.pi)) := by
    rintro s ⟨hs, hy_in, hx_out⟩
    rw [mem_closedSphericalCap] at hy_in hx_out; push Not at hx_out
    rw [inner_polarSphere_self] at hx_out
    have hα_lt_s := hα_lt s hs hx_out
    have hinner_y : ⟪(polarSphere x (-u, s) : W), (y : W)⟫ = Real.cos (s + d) := by
      rw [coe_polarSphere, show (((-u : sphere (0 : (ℝ ∙ (x : W))ᗮ) 1) : (ℝ ∙ (x : W))ᗮ) : W) =
        -((u : (ℝ ∙ (x : W))ᗮ) : W) from rfl, hy_eq]
      simp only [smul_neg, inner_add_left, inner_add_right, inner_neg_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, hu1,
        hxu, hux, one_pow, mul_one, mul_zero, neg_zero, add_zero, zero_add]; rw [Real.cos_add]; ring
    rw [hinner_y] at hy_in
    have hsd_gt_pi : Real.pi < s + d := by
      by_contra hle; push Not at hle
      have h1 := Real.strictAntiOn_cos ⟨hα0, by linarith⟩ ⟨by linarith [hs.1], hle⟩
        (by linarith : α < s + d)
      linarith
    have ht_le : 2 * Real.pi - (s + d) ≤ α := by
      by_contra hgt; push Not at hgt
      have h1 := Real.strictAntiOn_cos ⟨hα0, by linarith⟩
        ⟨by linarith [hs.2], by linarith [hs.1]⟩ hgt
      rw [Real.cos_two_pi_sub] at h1; linarith
    exact ⟨⟨by linarith [hs.2], by linarith⟩, by linarith [hs.2], by linarith [hs.1]⟩
  have hle_neg : volume {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (-u, s) ∈ S} ≤
      volume (Icc α (d + α) ∩ Ioo Real.pi (2 * Real.pi)) := (measure_mono hsub_neg).trans_eq
    ((Measure.measurePreserving_sub_left (volume : Measure ℝ) (2 * Real.pi)).measure_preimage
      (measurableSet_Icc.inter measurableSet_Ioo).nullMeasurableSet)
  have hdisj_I : Disjoint (Icc α (d + α) ∩ Ioo (0 : ℝ) Real.pi)
      (Icc α (d + α) ∩ Ioo Real.pi (2 * Real.pi)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.2.1.le h1.2.2
  calc volume {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (u, s) ∈ S} +
        volume {s ∈ Ioo (0 : ℝ) Real.pi | polarSphere x (-u, s) ∈ S}
      ≤ volume ((Icc α (d + α) ∩ Ioo (0 : ℝ) Real.pi) ∪
          (Icc α (d + α) ∩ Ioo Real.pi (2 * Real.pi))) := by
        rw [measure_union hdisj_I (measurableSet_Icc.inter measurableSet_Ioo)]
        exact add_le_add (measure_mono hsub_pos) hle_neg
    _ ≤ volume (Icc α (d + α)) := measure_mono (union_subset inter_subset_left inter_subset_left)
    _ = ENNReal.ofReal d := by rw [Real.volume_Icc]; ring_nf

/-- Spherical crescent area bound on `S²`: for any two unit vectors `x, y ∈ S²` and radius
`ε ∈ (0, π / 2)`, the crescent `closedSphericalCap y (cos ε) \ closedSphericalCap x (cos ε)`
has surface measure at most `2 * sin ε * sphericalDist x y`. -/
theorem toSphere_volume_closedSphericalCap_sdiff_le
    (x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (Metric.closedSphericalCap (y : EuclideanSpace ℝ (Fin 3)) (Real.cos ε) \
       Metric.closedSphericalCap (x : EuclideanSpace ℝ (Fin 3)) (Real.cos ε)) ≤
      ENNReal.ofReal (2 * Real.sin ε * Metric.sphericalDist x y) := by
  by_cases hxy : x = y
  · subst hxy; simp
  set S : Set S2 :=
    closedSphericalCap (y : E3) (Real.cos ε) \ closedSphericalCap (x : E3) (Real.cos ε)
  have hS_meas : MeasurableSet S := (isClosed_closedSphericalCap _ _).measurableSet.diff
    (isClosed_closedSphericalCap _ _).measurableSet
  obtain ⟨e₂, he₂x, he₂y⟩ : ∃ e₂ : S2, ⟪(e₂ : E3), (x : E3)⟫ = 0 ∧ ⟪(e₂ : E3), (y : E3)⟫ = 0 := by
    set P : Submodule ℝ E3 := Submodule.span ℝ ({(x : E3), (y : E3)} : Set E3)
    have hP_le : Module.finrank ℝ P ≤ 2 :=
      (finrank_span_le_card (R := ℝ) ({(x : E3), (y : E3)} : Set E3)).trans (by
        have h2 : ({(x : E3), (y : E3)} : Set E3).toFinset.card ≤ 2 := by
          simpa using (Finset.card_le_two (a := (x : E3)) (b := (y : E3)))
        exact_mod_cast h2)
    have hP_orth_pos : 0 < Module.finrank ℝ Pᗮ := by
      have := Submodule.finrank_add_finrank_orthogonal P
      have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin; omega
    have : Nontrivial Pᗮ := Module.nontrivial_of_finrank_pos hP_orth_pos
    obtain ⟨v0, hv0⟩ := exists_ne (0 : Pᗮ)
    have hv0_ne : (v0 : E3) ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have horth : ∀ z ∈ ({(x : E3), (y : E3)} : Set E3), ⟪‖(v0 : E3)‖⁻¹ • (v0 : E3), z⟫ = 0 :=
      fun z hz ↦ by
        rw [real_inner_smul_left, real_inner_comm,
          Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span hz) v0.2, mul_zero]
    exact ⟨⟨‖(v0 : E3)‖⁻¹ • (v0 : E3), by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv,
      norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0_ne)]⟩,
      horth _ (by simp), horth _ (by simp)⟩
  have hW_fin : Module.finrank ℝ (ℝ ∙ (e₂ : E3))ᗮ = 2 := by
    have he0 : (e₂ : E3) ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp e₂.2; simp [h0] at this
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (e₂ : E3))
    have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [finrank_span_singleton he0, h3] at hadd; omega
  let W := (ℝ ∙ (e₂ : E3))ᗮ
  let x' : sphere (0 : W) 1 :=
    ⟨⟨(x : E3), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he₂x⟩, by simp⟩
  let y' : sphere (0 : W) 1 :=
    ⟨⟨(y : E3), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr he₂y⟩, by simp⟩
  have hdist_eq : sphericalDist x' y' = sphericalDist x y := by
    rw [sphericalDist_def, sphericalDist_def]; rfl
  have hpolar : σ S = ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t) *
        (volume : Measure W).toSphere {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S} := by
    have h1 := lintegral_toSphere_eq_lintegral_polar
      (hd := by rw [finrank_euclideanSpace_fin]; norm_num) e₂
      (f := S.indicator 1) (measurable_const.indicator hS_meas)
    rw [lintegral_indicator_one hS_meas] at h1; rw [show σ S = _ from h1]
    have hfin3 : Module.finrank ℝ E3 - 2 = 1 := by rw [finrank_euclideanSpace_fin]
    have hrw : (∫⁻ θ : sphere (0 : W) 1, (∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E3 - 2)) *
            S.indicator 1 (polarSphere e₂ (θ, t))) ∂(volume : Measure W).toSphere) =
        ∫⁻ θ : sphere (0 : W) 1, (∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t) * S.indicator 1 (polarSphere e₂ (θ, t)))
          ∂(volume : Measure W).toSphere :=
      lintegral_congr fun _ ↦ setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
        rw [hfin3, pow_one]
    have hmeas_un : Measurable (Function.uncurry fun (θ : sphere (0 : W) 1) (t : ℝ) ↦
        ENNReal.ofReal (Real.sin t) * S.indicator (1 : S2 → ℝ≥0∞) (polarSphere e₂ (θ, t))) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_sin.measurable.comp measurable_snd)).mul
        ((measurable_const.indicator hS_meas).comp (continuous_polarSphere e₂).measurable)
    rw [hrw, lintegral_lintegral_swap (μ := (volume : Measure W).toSphere)
      (ν := (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi)) hmeas_un.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; congr 1
    have hmsl : MeasurableSet {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S} := hS_meas.preimage
      ((continuous_polarSphere e₂).comp (continuous_id.prodMk continuous_const)).measurable
    rw [← lintegral_indicator_one hmsl]
    exact lintegral_congr fun θ ↦ by by_cases h : polarSphere e₂ (θ, t) ∈ S <;> simp [h]
  rw [show (volume : Measure E3).toSphere S = σ S from rfl, hpolar]
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
  have hinner_orth : ∀ (θ : sphere (0 : W) 1) (t : ℝ) (z : W),
      ⟪(polarSphere e₂ (θ, t) : E3), (z : E3)⟫ = Real.sin t * ⟪(θ : W), z⟫ := fun _ _ z ↦ by
    rw [coe_polarSphere, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2, mul_zero, zero_add]; rfl
  have hpt : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      ENNReal.ofReal (Real.sin t) *
          (volume : Measure W).toSphere {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S} ≤
        (Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε)).indicator
          (fun s ↦ ENNReal.ofReal (Real.sin s) * ENNReal.ofReal (sphericalDist x y)) t := by
    intro t ht
    by_cases htin : t ∈ Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε)
    · rw [indicator_of_mem htin]
      have hsin_ge : Real.cos ε ≤ Real.sin t := by
        rw [show Real.sin t = Real.cos |t - Real.pi / 2| by
          rw [Real.cos_abs, Real.cos_sub_pi_div_two]]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [htin.1], by linarith [htin.2]⟩⟩
          ⟨hε0.le, by linarith⟩ (abs_le.mpr ⟨by linarith [htin.1], by linarith [htin.2]⟩)
      have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le hcos_pos hsin_ge
      set c : ℝ := Real.cos ε / Real.sin t
      have hsl : {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S} =
          closedSphericalCap (y' : W) c \ closedSphericalCap (x' : W) c := by
        ext θ; simp only [mem_ofPred_eq, S, Set.mem_sdiff, mem_closedSphericalCap]
        have hx1 := hinner_orth θ t x'.1; have hy1 := hinner_orth θ t y'.1
        change Real.cos ε ≤ ⟪(polarSphere e₂ (θ, t) : E3), (y'.1 : E3)⟫ ∧
          ¬Real.cos ε ≤ ⟪(polarSphere e₂ (θ, t) : E3), (x'.1 : E3)⟫ ↔ _
        rw [hx1, hy1]; simp only [c, div_le_iff₀ hsin_pos, mul_comm (Real.sin t)]
      rw [hsl]; gcongr; rw [← hdist_eq]
      exact toSphere_closedCap_sdiff_finrank_two hW_fin x' y' (div_pos hcos_pos hsin_pos)
        ((div_le_one hsin_pos).mpr hsin_ge)
    · rw [indicator_of_notMem htin]
      have hsin_lt : Real.sin t < Real.cos ε := by
        rw [show Real.sin t = Real.cos |t - Real.pi / 2| by
          rw [Real.cos_abs, Real.cos_sub_pi_div_two]]
        have hgt : ε < |t - Real.pi / 2| := by
          rw [mem_Icc] at htin; push Not at htin
          by_cases h1 : Real.pi / 2 - ε ≤ t
          · rw [abs_of_pos (by linarith [htin h1])]; linarith [htin h1]
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        exact Real.strictAntiOn_cos ⟨hε0.le, by linarith⟩
          ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ hgt
      have hempty : {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S} = ∅ := by
        ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hy_in, _⟩; rw [mem_closedSphericalCap] at hy_in
        have hy1 : ⟪(polarSphere e₂ (θ, t) : E3), (y : E3)⟫ = Real.sin t * ⟪(θ : W), (y' : W)⟫ :=
          hinner_orth θ t y'.1
        rw [hy1] at hy_in
        have hle1 : ⟪(θ : W), (y' : W)⟫ ≤ 1 := (real_inner_le_norm _ _).trans_eq (by
          rw [mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp y'.2, mul_one])
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le ht.2.le]
      rw [hempty, measure_empty, mul_zero]
  have hint_sin : ∫⁻ t in Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε), ENNReal.ofReal (Real.sin t) =
      ENNReal.ofReal (2 * Real.sin ε) := by
    have hae : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (Real.pi / 2 - ε) (Real.pi / 2 + ε)),
        0 ≤ Real.sin t := (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2]))
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← ofReal_integral_eq_lintegral_ofReal Real.continuous_sin.integrableOn_Ioc hae,
      ← intervalIntegral.integral_of_le (by linarith : Real.pi / 2 - ε ≤ Real.pi / 2 + ε),
      integral_sin]
    congr 1; rw [Real.cos_pi_div_two_sub, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    ring
  calc ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t) *
          (volume : Measure W).toSphere {θ : sphere (0 : W) 1 | polarSphere e₂ (θ, t) ∈ S}
      ≤ ∫⁻ t in Ioo (0 : ℝ) Real.pi, (Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε)).indicator
          (fun s ↦ ENNReal.ofReal (Real.sin s) * ENNReal.ofReal (sphericalDist x y)) t :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)
    _ = (∫⁻ t in Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε), ENNReal.ofReal (Real.sin t)) *
          ENNReal.ofReal (sphericalDist x y) := by
        rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          inter_eq_left.mpr (show Icc (Real.pi / 2 - ε) (Real.pi / 2 + ε) ⊆ Ioo (0 : ℝ) Real.pi
            from fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
        exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable)
    _ = ENNReal.ofReal (2 * Real.sin ε * sphericalDist x y) := by
        rw [hint_sin, ← ENNReal.ofReal_mul
          (by linarith [Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)])]

/-! ### Part 3: Cap Areas, Two-Point Polarization, and Schmidt's Brunn--Minkowski Inequality -/

private lemma σ_ne_top (A : Set S2) : σ A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
  ((measure_mono (subset_univ _)).trans_eq toSphere_volume_univ_fin3)

private lemma σ_inner_eq_zero (a : S2) (t : ℝ) : σ {x : S2 | ⟪(x : E3), (a : E3)⟫ = t} = 0 := by
  set L : Set S2 := {x : S2 | ⟪(x : E3), (a : E3)⟫ = t}
  have hL_meas : MeasurableSet L :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have h1 := lintegral_toSphere_eq_lintegral_polar
    (hd := by rw [finrank_euclideanSpace_fin]; norm_num) a
    (f := L.indicator 1) (measurable_const.indicator hL_meas)
  rw [lintegral_indicator_one hL_meas] at h1; rw [show σ L = _ from h1]
  have hzero_inner : ∀ θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1,
      ∫⁻ s in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin s ^ (Module.finrank ℝ E3 - 2)) *
        L.indicator 1 (polarSphere a (θ, s)) = 0 := fun θ ↦ by
    have hsub : {s ∈ Ioo (0 : ℝ) Real.pi | Real.cos s = t}.Subsingleton := fun s₁ hs₁ s₂ hs₂ ↦
      Real.strictAntiOn_cos.injOn ⟨hs₁.1.1.le, hs₁.1.2.le⟩ ⟨hs₂.1.1.le, hs₂.1.2.le⟩
        (hs₁.2.trans hs₂.2.symm)
    have hnull : (volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi) {s | Real.cos s = t} = 0 := by
      rw [Measure.restrict_apply
        (isClosed_eq Real.continuous_cos continuous_const).measurableSet, inter_comm]
      exact hsub.countable.measure_zero _
    have hae : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioo (0 : ℝ) Real.pi),
        ENNReal.ofReal (Real.sin s ^ (Module.finrank ℝ E3 - 2)) *
          L.indicator 1 (polarSphere a (θ, s)) = 0 := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs
      have hnot : polarSphere a (θ, s) ∉ L := by
        simp only [L, mem_ofPred_eq, inner_polarSphere_self]; exact hs
      simp [hnot]
    rw [lintegral_congr_ae hae, lintegral_zero]
  simp_rw [hzero_inner]; exact lintegral_zero

private lemma σ_openCap_eq_closedCap (a : S2) (t : ℝ) :
    σ (openSphericalCap (a : E3) t) = σ (closedSphericalCap (a : E3) t) := by
  have hunion : closedSphericalCap (a : E3) t =
      openSphericalCap (a : E3) t ∪ {x : S2 | ⟪(x : E3), (a : E3)⟫ = t} := by
    ext x; simp only [mem_closedSphericalCap, mem_union, mem_openSphericalCap, mem_ofPred_eq]
    exact le_iff_lt_or_eq.trans (by tauto)
  have hdisj : Disjoint (openSphericalCap (a : E3) t) {x : S2 | ⟪(x : E3), (a : E3)⟫ = t} :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      rw [mem_openSphericalCap] at h1; rw [mem_ofPred_eq] at h2; linarith
  rw [hunion, measure_union hdisj
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet,
    σ_inner_eq_zero, add_zero]

private lemma σ_closedCap_fin3 (a : S2) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    σ (closedSphericalCap (a : E3) (Real.cos r)) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  set C : Set S2 := closedSphericalCap (a : E3) (Real.cos r)
  have hC_meas : MeasurableSet C := (isClosed_closedSphericalCap _ _).measurableSet
  have h1 := lintegral_toSphere_eq_lintegral_polar
    (hd := by rw [finrank_euclideanSpace_fin]; norm_num) a
    (f := C.indicator 1) (measurable_const.indicator hC_meas)
  rw [lintegral_indicator_one hC_meas] at h1; rw [show σ C = _ from h1]
  have hfin3 : Module.finrank ℝ E3 - 2 = 1 := by rw [finrank_euclideanSpace_fin]
  have hfin2 : Module.finrank ℝ (ℝ ∙ (a : E3))ᗮ = 2 := by
    have ha0 : (a : E3) ≠ 0 := fun h0 ↦ by
      have := mem_sphere_zero_iff_norm.mp a.2; simp [h0] at this
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (a : E3))
    have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
    rw [finrank_span_singleton ha0, h3] at hadd; omega
  have hinner : ∀ θ : sphere (0 : (ℝ ∙ (a : E3))ᗮ) 1,
      ∫⁻ t in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E3 - 2)) *
        C.indicator 1 (polarSphere a (θ, t)) = ENNReal.ofReal (1 - Real.cos r) := fun θ ↦ by
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin t ^ (Module.finrank ℝ E3 - 2)) *
            C.indicator 1 (polarSphere a (θ, t)) =
        ∫⁻ t in Ioo (0 : ℝ) Real.pi,
          (Ioc (0 : ℝ) r).indicator (fun s ↦ ENNReal.ofReal (Real.sin s)) t := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [hfin3, pow_one]
      by_cases htr : t ≤ r
      · have hmem : polarSphere a (θ, t) ∈ C := by
          rw [mem_closedSphericalCap, inner_polarSphere_self]
          exact Real.strictAntiOn_cos.antitoneOn ⟨ht.1.le, ht.2.le⟩ ⟨hr0, hrpi⟩ htr
        have htIoc : t ∈ Ioc (0 : ℝ) r := ⟨ht.1, htr⟩
        rw [indicator_of_mem hmem, Pi.one_apply, mul_one, indicator_of_mem htIoc]
      · have hnot : polarSphere a (θ, t) ∉ C := by
          rw [mem_closedSphericalCap, inner_polarSphere_self]; push Not at htr ⊢
          exact Real.strictAntiOn_cos ⟨hr0, hrpi⟩ ⟨ht.1.le, ht.2.le⟩ htr
        have htnot : t ∉ Ioc (0 : ℝ) r := fun h ↦ htr h.2
        rw [indicator_of_notMem hnot, mul_zero, indicator_of_notMem htnot]
    rw [hcongr, lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
    have hae_set : (Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) Real.pi : Set ℝ) =ᵐ[volume] Ioc (0 : ℝ) r := by
      have hsub1 : Ioo (0 : ℝ) r ⊆ Ioc (0 : ℝ) r ∩ Ioo (0 : ℝ) Real.pi :=
        fun t ht ↦ ⟨⟨ht.1, ht.2.le⟩, ht.1, lt_of_lt_of_le ht.2 hrpi⟩
      exact ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty],
        measure_mono_null (sdiff_subset_sdiff_right hsub1) (ae_eq_set.mp Ioo_ae_eq_Ioc).2⟩
    rw [Measure.restrict_congr_set hae_set]
    have hae : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) r), 0 ≤ Real.sin t :=
      (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht ↦
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.trans hrpi))
    rw [← ofReal_integral_eq_lintegral_ofReal Real.continuous_sin.integrableOn_Ioc hae,
      ← intervalIntegral.integral_of_le hr0, integral_sin, Real.cos_zero]
  simp_rw [hinner]
  rw [lintegral_const, toSphere_univ_finrank_two hfin2,
    ← ENNReal.ofReal_mul (by linarith [Real.cos_le_one r])]; ring_nf

private lemma σ_openCap_fin3 (a : S2) {r : ℝ} (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi) :
    σ (openSphericalCap (a : E3) (Real.cos r)) =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r)) := by
  rw [σ_openCap_eq_closedCap, σ_closedCap_fin3 a hr0 hrpi]

private lemma σ_pos_of_isOpen_nonempty {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < σ U := by
  rcases hne with ⟨x, hx⟩; rcases isOpen_iff.mp hU x hx with ⟨ρ, hρ, hball⟩
  set δ : ℝ := min (ρ / 2) (Real.pi / 2)
  have hδ0 : 0 < δ := lt_min (half_pos hρ) (half_pos Real.pi_pos)
  have hδpi : δ ≤ Real.pi := le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
  have hsub : openSphericalCap (x : E3) (Real.cos δ) ⊆ U := fun y hy ↦ hball
    (lt_of_le_of_lt (dist_le_sphericalDist y x)
      (lt_of_lt_of_le ((sphericalDist_lt_iff_mem_openCap x y hδ0.le hδpi).2 hy)
        (by linarith [min_le_left (ρ / 2) (Real.pi / 2)])))
  have hcos_lt : Real.cos δ < 1 := by
    have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hδ0.le, hδpi⟩ hδ0
    rwa [Real.cos_zero] at this
  have hpos : 0 < ENNReal.ofReal (2 * Real.pi * (1 - Real.cos δ)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (by positivity) (by linarith))
  rw [← σ_openCap_fin3 x hδ0.le hδpi] at hpos; exact lt_of_lt_of_le hpos (measure_mono hsub)

/-! #### Hyperplane reflection and two-point polarization on `S²` -/

private def reflectLin (a : S2) : E3 ≃ₗᵢ[ℝ] E3 :=
  { toLinearEquiv := LinearEquiv.ofInvolutive
      { toFun := fun x ↦ x - (2 * ⟪x, (a : E3)⟫) • (a : E3)
        map_add' := fun x y ↦ by rw [inner_add_left, mul_add, add_smul]; abel
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, real_inner_smul_left, smul_sub, smul_smul]; ring_nf }
      (fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp a.2, one_pow, mul_one]
        rw [show 2 * (⟪x, (a : E3)⟫ - 2 * ⟪x, (a : E3)⟫) = -(2 * ⟪x, (a : E3)⟫) by ring,
          neg_smul, sub_neg_eq_add, sub_add_cancel])
    norm_map' := fun x ↦ by
      have hsq : ‖x - (2 * ⟪x, (a : E3)⟫) • (a : E3)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
          inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_comm (a : E3) x]
        simp only [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp a.2]; ring
      change ‖x - (2 * ⟪x, (a : E3)⟫) • (a : E3)‖ = ‖x‖
      nlinarith [norm_nonneg (x - (2 * ⟪x, (a : E3)⟫) • (a : E3)), norm_nonneg x] }

private def sphereReflect (a : S2) : S2 ≃ S2 := (reflectLin a).sphereEquiv 1

private lemma coe_sphereReflect (a x : S2) :
    (sphereReflect a x : E3) = (x : E3) - (2 * ⟪(x : E3), (a : E3)⟫) • (a : E3) :=
  LinearIsometryEquiv.coe_sphereEquiv_apply (reflectLin a) 1 x

private lemma sphereReflect_involutive (a x : S2) : sphereReflect a (sphereReflect a x) = x := by
  ext1; rw [coe_sphereReflect, coe_sphereReflect, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp a.2, one_pow, mul_one,
    show 2 * (⟪(x : E3), (a : E3)⟫ - 2 * ⟪(x : E3), (a : E3)⟫) =
      -(2 * ⟪(x : E3), (a : E3)⟫) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma inner_sphereReflect_self (a x : S2) :
    ⟪(sphereReflect a x : E3), (a : E3)⟫ = -⟪(x : E3), (a : E3)⟫ := by
  rw [coe_sphereReflect, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mem_sphere_zero_iff_norm.mp a.2, one_pow, mul_one]; ring

private lemma inner_sphereReflect_right (a x y : S2) :
    ⟪(x : E3), (sphereReflect a y : E3)⟫ =
      ⟪(x : E3), (y : E3)⟫ - 2 * ⟪(x : E3), (a : E3)⟫ * ⟪(y : E3), (a : E3)⟫ := by
  rw [coe_sphereReflect, inner_sub_right, real_inner_smul_right]; ring

private lemma sphericalDist_sphereReflect (a x y : S2) :
    sphericalDist (sphereReflect a x) (sphereReflect a y) = sphericalDist x y := by
  dsimp only [sphereReflect]
  rw [sphericalDist_def, sphericalDist_def, LinearIsometryEquiv.coe_sphereEquiv_apply,
    LinearIsometryEquiv.coe_sphereEquiv_apply, (reflectLin a).inner_map_map]

private lemma dist_sphereReflect (a x y : S2) :
    dist (sphereReflect a x) (sphereReflect a y) = dist x y :=
  (LinearIsometryEquiv.isometry_sphereEquiv (reflectLin a) 1).dist_eq x y

private lemma continuous_sphereReflect (a : S2) : Continuous (sphereReflect a) :=
  (LinearIsometryEquiv.isometry_sphereEquiv (reflectLin a) 1).continuous

private lemma σ_image_sphereReflect (a : S2) (A : Set S2) : σ (sphereReflect a '' A) = σ A :=
  toSphere_volume_image_sphereEquiv (reflectLin a) A

private lemma sphereReflect_image_eq_preimage (a : S2) (A : Set S2) :
    sphereReflect a '' A = sphereReflect a ⁻¹' A := by
  ext x; exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ by simpa [sphereReflect_involutive] using hy,
    fun hx ↦ ⟨sphereReflect a x, hx, sphereReflect_involutive a x⟩⟩

private lemma σ_split_hemispheres (a : S2) {A : Set S2} (hA : MeasurableSet A) :
    σ A = σ (A ∩ openHemisphere (a : E3)) + σ (A ∩ openHemisphere (-(a : E3))) := by
  have ha0 : (a : E3) ≠ 0 := fun h0 ↦ by
    have := mem_sphere_zero_iff_norm.mp a.2; simp [h0] at this
  have hpart : A = (A ∩ openHemisphere (a : E3)) ∪ (A ∩ openHemisphere (-(a : E3))) ∪
      (A ∩ {x : S2 | ⟪(x : E3), (a : E3)⟫ = 0}) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_openHemisphere, inner_neg_right, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (fun h ↦ h.elim And.left And.left) And.left⟩
    rcases lt_trichotomy ⟪(x : E3), (a : E3)⟫ 0 with hlt | heq | hgt
    · exact Or.inl (Or.inr ⟨hx, by linarith⟩)
    · exact Or.inr ⟨hx, heq⟩
    · exact Or.inl (Or.inl ⟨hx, hgt⟩)
  have hmeas_eq : MeasurableSet (A ∩ {x : S2 | ⟪(x : E3), (a : E3)⟫ = 0}) := hA.inter
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hdisj1 : Disjoint (A ∩ openHemisphere (a : E3)) (A ∩ openHemisphere (-(a : E3))) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      have hp := mem_openHemisphere.mp h1.2; have hn := mem_openHemisphere.mp h2.2
      rw [inner_neg_right] at hn; linarith
  have hdisj2 : Disjoint ((A ∩ openHemisphere (a : E3)) ∪ (A ∩ openHemisphere (-(a : E3))))
      (A ∩ {x : S2 | ⟪(x : E3), (a : E3)⟫ = 0}) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      have h0 : ⟪(x : E3), (a : E3)⟫ = 0 := h2.2
      rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
      · rw [mem_openHemisphere] at h; linarith
      · rw [mem_openHemisphere, inner_neg_right] at h; linarith
  conv_lhs => rw [hpart]
  rw [measure_union hdisj2 hmeas_eq,
    measure_union hdisj1 (hA.inter (isOpen_openHemisphere _).measurableSet),
    measure_mono_null inter_subset_right (toSphere_volume_greatCircle_eq_zero ha0), add_zero]

private def polarize (a : S2) (A : Set S2) : Set S2 :=
  ((A ∪ sphereReflect a '' A) ∩ closedHemisphere (a : E3)) ∪
  ((A ∩ sphereReflect a '' A) ∩ closedHemisphere (-(a : E3)))

private lemma isClosed_polarize (a : S2) {A : Set S2} (hA : IsClosed A) :
    IsClosed (polarize a A) := by
  have himg : IsClosed (sphereReflect a '' A) := by
    rw [sphereReflect_image_eq_preimage]; exact hA.preimage (continuous_sphereReflect a)
  exact ((hA.union himg).inter (isClosed_closedHemisphere _)).union
    ((hA.inter himg).inter (isClosed_closedHemisphere _))

private lemma polarize_nonempty (a : S2) {A : Set S2} (hA : A.Nonempty) :
    (polarize a A).Nonempty := by
  rcases hA with ⟨x, hx⟩
  by_cases h : 0 ≤ ⟪(x : E3), (a : E3)⟫
  · exact ⟨x, Or.inl ⟨Or.inl hx, mem_closedHemisphere.mpr h⟩⟩
  · exact ⟨sphereReflect a x, Or.inl ⟨Or.inr ⟨x, hx, rfl⟩,
      mem_closedHemisphere.mpr (by rw [inner_sphereReflect_self]; linarith)⟩⟩

private lemma σ_polarize (a : S2) {A : Set S2} (hA : MeasurableSet A) : σ (polarize a A) = σ A := by
  have himg_meas : MeasurableSet (sphereReflect a '' A) := by
    rw [sphereReflect_image_eq_preimage]; exact hA.preimage (continuous_sphereReflect a).measurable
  have hP_meas : MeasurableSet (polarize a A) :=
    ((hA.union himg_meas).inter (isClosed_closedHemisphere _).measurableSet).union
      ((hA.inter himg_meas).inter (isClosed_closedHemisphere _).measurableSet)
  rw [σ_split_hemispheres a hP_meas, σ_split_hemispheres a hA]
  have hpos : polarize a A ∩ openHemisphere (a : E3) =
      (A ∩ openHemisphere (a : E3)) ∪ (sphereReflect a '' A ∩ openHemisphere (a : E3)) := by
    ext x; simp only [polarize, mem_inter_iff, mem_union, mem_openHemisphere,
      mem_closedHemisphere, inner_neg_right]
    exact ⟨fun ⟨h, hp⟩ ↦ h.elim (fun ⟨h1, _⟩ ↦ h1.elim (fun hx ↦ Or.inl ⟨hx, hp⟩)
        (fun hx ↦ Or.inr ⟨hx, hp⟩)) (fun ⟨_, h2⟩ ↦ by linarith),
      fun h ↦ h.elim (fun ⟨hx, hp⟩ ↦ ⟨Or.inl ⟨Or.inl hx, hp.le⟩, hp⟩)
        (fun ⟨hx, hp⟩ ↦ ⟨Or.inl ⟨Or.inr hx, hp.le⟩, hp⟩)⟩
  have hneg : polarize a A ∩ openHemisphere (-(a : E3)) =
      (A ∩ sphereReflect a '' A) ∩ openHemisphere (-(a : E3)) := by
    ext x; simp only [polarize, mem_inter_iff, mem_union, mem_openHemisphere,
      mem_closedHemisphere, inner_neg_right]
    exact ⟨fun ⟨h, hn⟩ ↦ h.elim (fun ⟨_, h2⟩ ↦ by linarith) (fun ⟨h1, _⟩ ↦ ⟨h1, hn⟩),
      fun ⟨h1, hn⟩ ↦ ⟨Or.inr ⟨h1, hn.le⟩, hn⟩⟩
  have himg_neg : sphereReflect a '' ((A ∩ sphereReflect a '' A) ∩ openHemisphere (-(a : E3))) =
      (A ∩ openHemisphere (a : E3)) ∩ (sphereReflect a '' A ∩ openHemisphere (a : E3)) := by
    ext x; simp only [mem_image, mem_inter_iff, mem_openHemisphere, inner_neg_right]
    constructor
    · rintro ⟨_, ⟨⟨hyA, z, hzA, rfl⟩, hyneg⟩, rfl⟩
      rw [sphereReflect_involutive]; rw [inner_sphereReflect_self] at hyneg
      exact ⟨⟨hzA, by linarith⟩, ⟨⟨sphereReflect a z, hyA, sphereReflect_involutive a z⟩,
        by linarith⟩⟩
    · rintro ⟨⟨hxA, hxpos⟩, ⟨y, hyA, rfl⟩, _⟩
      rw [inner_sphereReflect_self] at hxpos
      exact ⟨y, ⟨⟨hyA, sphereReflect a y, hxA, sphereReflect_involutive a y⟩, by linarith⟩, rfl⟩
  have himg_Hneg : sphereReflect a '' (A ∩ openHemisphere (-(a : E3))) =
      sphereReflect a '' A ∩ openHemisphere (a : E3) := by
    ext x; simp only [mem_image, mem_inter_iff, mem_openHemisphere, inner_neg_right]
    refine ⟨fun ⟨y, ⟨hyA, hn⟩, h⟩ ↦ h ▸ ⟨⟨y, hyA, rfl⟩, ?_⟩,
      fun ⟨⟨y, hyA, h⟩, hp⟩ ↦ ⟨y, ⟨hyA, ?_⟩, h⟩⟩
    · rw [inner_sphereReflect_self]; linarith
    · rw [← h, inner_sphereReflect_self] at hp; linarith
  rw [hpos, hneg,
    ← σ_image_sphereReflect a ((A ∩ sphereReflect a '' A) ∩ openHemisphere (-(a : E3))),
    himg_neg, measure_union_add_inter _ (himg_meas.inter (isOpen_openHemisphere _).measurableSet),
    ← himg_Hneg, σ_image_sphereReflect]

private lemma openSphericalThickening_polarize_subset (a : S2) (A : Set S2) (ε : ℝ) :
    openSphericalThickening (polarize a A) ε ⊆ polarize a (openSphericalThickening A ε) := by
  rintro x ⟨y, hy, hxy⟩
  by_cases hx : 0 ≤ ⟪(x : E3), (a : E3)⟫
  · refine Or.inl ⟨?_, mem_closedHemisphere.mpr hx⟩
    rcases hy.elim And.left (fun h ↦ Or.inl h.1.1) with hyA | ⟨z, hzA, rfl⟩
    · exact Or.inl ⟨y, hyA, hxy⟩
    · exact Or.inr ⟨sphereReflect a x, ⟨z, hzA, by
        rwa [← sphericalDist_sphereReflect a (sphereReflect a x) z, sphereReflect_involutive]⟩,
        sphereReflect_involutive a x⟩
  · push Not at hx
    refine Or.inr ⟨?_, mem_closedHemisphere.mpr (by rw [inner_neg_right]; linarith)⟩
    rcases hy with ⟨hyU, hya⟩ | ⟨⟨hyA, z, hzA, rfl⟩, _⟩
    · rw [mem_closedHemisphere] at hya
      have hdist_refl : sphericalDist x (sphereReflect a y) < ε :=
        lt_of_le_of_lt (by rw [sphericalDist_le_iff, inner_sphereReflect_right]; nlinarith) hxy
      rcases hyU with hyA | ⟨z, hzA, rfl⟩
      · exact ⟨⟨y, hyA, hxy⟩, ⟨sphereReflect a x, ⟨y, hyA, by
          rwa [← sphericalDist_sphereReflect a (sphereReflect a x) y, sphereReflect_involutive]⟩,
          sphereReflect_involutive a x⟩⟩
      · rw [sphereReflect_involutive] at hdist_refl
        exact ⟨⟨z, hzA, hdist_refl⟩, ⟨sphereReflect a x, ⟨z, hzA, by
          rwa [← sphericalDist_sphereReflect a (sphereReflect a x) z, sphereReflect_involutive]⟩,
          sphereReflect_involutive a x⟩⟩
    · exact ⟨⟨sphereReflect a z, hyA, hxy⟩, ⟨sphereReflect a x, ⟨z, hzA, by
        rwa [← sphericalDist_sphereReflect a (sphereReflect a x) z, sphereReflect_involutive]⟩,
        sphereReflect_involutive a x⟩⟩

private lemma σ_openSphericalThickening_polarize_le (a : S2) (A : Set S2) (ε : ℝ) :
    σ (openSphericalThickening (polarize a A) ε) ≤ σ (openSphericalThickening A ε) :=
  (measure_mono (openSphericalThickening_polarize_subset a A ε)).trans_eq
    (σ_polarize a (isOpen_openSphericalThickening A ε).measurableSet)

/-! #### Semicontinuity on `TopologicalSpace.NonemptyCompacts S2` -/

private lemma iInter_openSphericalThickening_eq_self {K : Set S2} (hK : IsClosed K) :
    (⋂ n : ℕ, openSphericalThickening K (1 / ((n : ℝ) + 1))) = K := by
  ext x; simp only [mem_iInter, openSphericalThickening, mem_ofPred_eq]
  refine ⟨fun hx ↦ ?_, fun hx n ↦ ⟨x, hx, by rw [sphericalDist_self]; positivity⟩⟩
  by_contra hxK
  obtain ⟨δ, hδ, hball⟩ := isOpen_iff.mp hK.isOpen_compl x hxK
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; obtain ⟨y, hyK, hlt⟩ := hx n
  exact hball (mem_ball.mpr (by
    rw [dist_comm]; exact lt_trans (lt_of_le_of_lt (dist_le_sphericalDist x y) hlt) hn)) hyK

private lemma upperSemicontinuous_σ_inter (C : Set S2) (hC : IsClosed C) :
    UpperSemicontinuous (fun K : TopologicalSpace.NonemptyCompacts S2 ↦
      (σ ((K : Set S2) ∩ C)).toReal) := by
  intro K₀ y hy
  let U : ℕ → Set S2 := fun n ↦ openSphericalThickening (K₀ : Set S2) (1 / ((n : ℝ) + 1))
  have hanti : Antitone (fun n ↦ U n ∩ C) := fun m n hmn x ⟨⟨z, hz, hlt⟩, hxC⟩ ↦
    ⟨⟨z, hz, lt_of_lt_of_le hlt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1))⟩, hxC⟩
  have hmeas : ∀ n, NullMeasurableSet (U n ∩ C) σ := fun n ↦
    ((isOpen_openSphericalThickening _ _).measurableSet.inter hC.measurableSet).nullMeasurableSet
  have hinter : (⋂ n : ℕ, U n ∩ C) = (K₀ : Set S2) ∩ C := by
    rw [← iInter_inter, iInter_openSphericalThickening_eq_self K₀.isCompact.isClosed]
  have htend : Tendsto (fun n ↦ (σ (U n ∩ C)).toReal) atTop (𝓝 ((σ ((K₀ : Set S2) ∩ C)).toReal)) :=
    (ENNReal.continuousAt_toReal (σ_ne_top _)).tendsto.comp
      (hinter ▸ tendsto_measure_iInter_atTop hmeas hanti ⟨0, σ_ne_top _⟩)
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hy)).exists
  have hopen := TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen
    (isOpen_openSphericalThickening (K₀ : Set S2) (1 / ((n : ℝ) + 1)))
  have hmem : K₀ ∈ {K : TopologicalSpace.NonemptyCompacts S2 | (K : Set S2) ⊆ U n} :=
    fun x hx ↦ ⟨x, hx, by rw [sphericalDist_self]; positivity⟩
  filter_upwards [hopen.mem_nhds hmem] with K hK
  exact lt_of_le_of_lt
    (ENNReal.toReal_mono (σ_ne_top _) (measure_mono (inter_subset_inter_left C hK))) hn

private lemma lowerSemicontinuous_σ_openThickening (ε : ℝ) :
    LowerSemicontinuous (fun K : TopologicalSpace.NonemptyCompacts S2 ↦
      (σ (openSphericalThickening (K : Set S2) ε)).toReal) := by
  intro K₀ y hy
  let W : ℕ → Set S2 := fun n ↦ openSphericalThickening (K₀ : Set S2) (ε - 1 / ((n : ℝ) + 1))
  have hmono : Monotone W := fun m n hmn x ⟨z, hz, hlt⟩ ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn'
    exact ⟨z, hz, by linarith⟩
  have hunion : (⋃ n : ℕ, W n) = openSphericalThickening (K₀ : Set S2) ε := by
    ext x; simp only [mem_iUnion, W, openSphericalThickening, mem_ofPred_eq]
    refine ⟨fun ⟨n, z, hz, hlt⟩ ↦ ⟨z, hz, lt_trans hlt (by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩, fun ⟨z, hz, hlt⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt); exact ⟨n, z, hz, by linarith⟩
  have htend : Tendsto (fun n ↦ (σ (W n)).toReal) atTop
      (𝓝 ((σ (openSphericalThickening (K₀ : Set S2) ε)).toReal)) :=
    (ENNReal.continuousAt_toReal (σ_ne_top _)).tendsto.comp
      (hunion ▸ tendsto_measure_iUnion_atTop hmono)
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hy)).exists
  set δ : ℝ := 1 / ((n : ℝ) + 1); have hδ : 0 < δ := by positivity
  let B : S2 → Set S2 := fun z ↦ {x : S2 | sphericalDist x z < δ / 2}
  have hB_open : ∀ z : S2, IsOpen (B z) := fun z ↦ isOpen_lt
    (continuous_sphericalDist.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨F, hFK₀, hFfin, hFcov⟩ := K₀.isCompact.elim_finite_subcover_image (fun z _ ↦ hB_open z)
    (fun z hz ↦ mem_biUnion hz (by simp [B, sphericalDist_self, half_pos hδ]))
  let V : Set (TopologicalSpace.NonemptyCompacts S2) :=
    ⋂ z ∈ F, {K : TopologicalSpace.NonemptyCompacts S2 | ((K : Set S2) ∩ B z).Nonempty}
  have hV_open : IsOpen V := hFfin.isOpen_biInter fun z _ ↦
    TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (hB_open z)
  have hV_mem : K₀ ∈ V := mem_iInter₂.mpr fun z hzF ↦
    ⟨z, hFK₀ hzF, by simp [B, sphericalDist_self, half_pos hδ]⟩
  filter_upwards [hV_open.mem_nhds hV_mem] with K hK
  have hW_sub : W n ⊆ openSphericalThickening (K : Set S2) ε := by
    rintro x ⟨z₀, hz₀, hxz₀⟩
    obtain ⟨z, hzF, hz₀z⟩ := mem_iUnion₂.mp (hFcov hz₀)
    obtain ⟨w, hwK, hwz⟩ := mem_iInter₂.mp hK z hzF
    refine ⟨w, hwK, ?_⟩
    have h1 := sphericalDist_triangle x z₀ w; have h2 := sphericalDist_triangle z₀ z w
    rw [sphericalDist_comm z w] at h2; simp only [B, mem_ofPred_eq] at hz₀z hwz; linarith
  exact lt_of_lt_of_le hn (ENNReal.toReal_mono (σ_ne_top _) (measure_mono hW_sub))

private lemma exists_mem_pos_ball_of_σ_pos {S : Set S2} (hS : 0 < σ S) :
    ∃ q ∈ S, ∀ δ > 0, 0 < σ (S ∩ ball q δ) := by
  by_contra h; push Not at h
  have hzero : ∀ q : S, ∃ δ > 0, σ (S ∩ ball q.1 δ) = 0 := fun q ↦ by
    obtain ⟨δ, hδ, hle⟩ := h q.1 q.2; exact ⟨δ, hδ, le_antisymm hle zero_le⟩
  choose δ hδpos hδzero using hzero
  obtain ⟨T, hTcount, hTcov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun q : S ↦ ball q.1 (δ q)) (fun _ ↦ isOpen_ball)
  have hScov : S ⊆ ⋃ q ∈ T, (S ∩ ball q.1 (δ q)) := fun x hx ↦ by
    have hxU : x ∈ ⋃ q : S, ball q.1 (δ q) :=
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδpos ⟨x, hx⟩)⟩
    rw [← hTcov] at hxU; rcases mem_iUnion₂.mp hxU with ⟨q, hqT, hxq⟩
    exact mem_iUnion₂.mpr ⟨q, hqT, hx, hxq⟩
  exact hS.ne' (measure_mono_null hScov ((measure_biUnion_null_iff hTcount).mpr fun q _ ↦ hδzero q))

/-- Schmidt's spherical Brunn--Minkowski inequality on `S²`: if a closed subset `K ⊆ S²` has
surface area `2π (1 - cos r)` (`0 < r`, `0 < ε`, `r + ε ≤ π`), then its geodesic `ε`-thickening
has surface area at least `2π (1 - cos (r + ε))`. -/
theorem toSphere_volume_sphericalThickening_ge
    {K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hK : IsClosed K)
    {r ε : ℝ} (hr0 : 0 < r) (hε0 : 0 < ε) (hrε : r + ε ≤ Real.pi)
    (hA : (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere K =
      ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r))) :
    ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (r + ε))) ≤
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (sphericalThickening K ε) := by
  have hrpi : r < Real.pi := by linarith
  have hcosr_lt : Real.cos r < 1 := by
    have := Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hr0.le, hrpi.le⟩ hr0
    rwa [Real.cos_zero] at this
  set A : ℝ := 2 * Real.pi * (1 - Real.cos r)
  have hA_pos : 0 < A := mul_pos (by positivity) (by linarith)
  have hK_ne : K.Nonempty := by
    by_contra hempty; rw [not_nonempty_iff_eq_empty.mp hempty, measure_empty] at hA
    exact (ENNReal.ofReal_pos.mpr hA_pos).ne hA
  let K₀ : TopologicalSpace.NonemptyCompacts S2 := ⟨⟨K, hK.isCompact⟩, hK_ne⟩
  let e : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  set C : Set S2 := closedSphericalCap (e : E3) (Real.cos r)
  have hC_area : σ C = ENNReal.ofReal A := σ_closedCap_fin3 e hr0.le hrpi.le
  let fArea : TopologicalSpace.NonemptyCompacts S2 → ℝ := fun L ↦ (σ (L : Set S2)).toReal
  let fThick : TopologicalSpace.NonemptyCompacts S2 → ℝ :=
    fun L ↦ (σ (openSphericalThickening (L : Set S2) ε)).toReal
  let fCap : TopologicalSpace.NonemptyCompacts S2 → ℝ := fun L ↦ (σ ((L : Set S2) ∩ C)).toReal
  have hfArea_usc : UpperSemicontinuous fArea := by
    simpa [fArea] using upperSemicontinuous_σ_inter univ isClosed_univ
  have hfCap_usc : UpperSemicontinuous fCap :=
    upperSemicontinuous_σ_inter C (isClosed_closedSphericalCap _ _)
  let ℱ : Set (TopologicalSpace.NonemptyCompacts S2) := {L | A ≤ fArea L ∧ fThick L ≤ fThick K₀}
  have hℱ_closed : IsClosed ℱ :=
    (isOpen_compl_iff.mp (by
      rw [show {L | A ≤ fArea L}ᶜ = {L | fArea L < A} by ext; simp]
      exact hfArea_usc.isOpen_preimage A)).inter
    (isOpen_compl_iff.mp (by
      rw [show {L | fThick L ≤ fThick K₀}ᶜ = {L | fThick K₀ < fThick L} by ext; simp]
      exact (lowerSemicontinuous_σ_openThickening ε).isOpen_preimage (fThick K₀)))
  have hK₀_mem : K₀ ∈ ℱ := ⟨by simp [fArea, K₀, σ, hA, ENNReal.toReal_ofReal hA_pos.le], le_refl _⟩
  obtain ⟨Kstar, hKstar_mem, hKstar_max⟩ :=
    (hfCap_usc.upperSemicontinuousOn ℱ).exists_isMaxOn ⟨K₀, hK₀_mem⟩ hℱ_closed.isCompact
  have hfCap_le : fCap Kstar ≤ A := by
    have := ENNReal.toReal_mono (σ_ne_top _)
      (measure_mono (inter_subset_right (s := (Kstar : Set S2)) (t := C)))
    rwa [hC_area, ENNReal.toReal_ofReal hA_pos.le] at this
  have hfCap_eq : fCap Kstar = A := by
    by_contra hne
    have hlt : fCap Kstar < A := lt_of_le_of_ne hfCap_le hne
    have hC_meas : MeasurableSet C := (isClosed_closedSphericalCap _ _).measurableSet
    have hKstar_meas : MeasurableSet (Kstar : Set S2) := Kstar.isCompact.isClosed.measurableSet
    have hC_diff_pos : 0 < σ (C \ (Kstar : Set S2)) := by
      have hadd := measure_sdiff_add_inter (μ := σ) (s := C) (t := (Kstar : Set S2)) hKstar_meas
      rw [inter_comm] at hadd; by_contra hle0; push Not at hle0
      rw [le_antisymm hle0 zero_le, zero_add] at hadd
      exact hne (by dsimp only [fCap]; rw [hadd, hC_area, ENNReal.toReal_ofReal hA_pos.le])
    have hopenCap_diff_ne :
        (openSphericalCap (e : E3) (Real.cos r) \ (Kstar : Set S2)).Nonempty := by
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have hsub : C \ (Kstar : Set S2) ⊆ {x : S2 | ⟪(x : E3), (e : E3)⟫ = Real.cos r} := by
        rintro x ⟨hxC, hxK⟩; rw [mem_closedSphericalCap] at hxC
        rcases lt_or_eq_of_le hxC with hlt' | heq'
        · exfalso; have : x ∈ openSphericalCap (e : E3) (Real.cos r) \ (Kstar : Set S2) :=
            ⟨mem_openSphericalCap.mpr hlt', hxK⟩
          rw [hempty] at this; exact this
        · exact heq'.symm
      exact hC_diff_pos.ne' (measure_mono_null hsub (σ_inner_eq_zero e (Real.cos r)))
    obtain ⟨p, hp_open, hp_notK⟩ := hopenCap_diff_ne
    obtain ⟨ρ, hρ_pos, hball_p⟩ := isOpen_iff.mp
      ((isOpen_openSphericalCap _ _).sdiff Kstar.isCompact.isClosed) p ⟨hp_open, hp_notK⟩
    have hK_diff_pos : 0 < σ ((Kstar : Set S2) \ C) := by
      have hadd := measure_sdiff_add_inter (μ := σ) (s := (Kstar : Set S2)) (t := C) hC_meas
      by_contra hle0; push Not at hle0; rw [le_antisymm hle0 zero_le, zero_add] at hadd
      have hfeq : fArea Kstar = fCap Kstar := by simp [fArea, fCap, hadd]
      linarith [hKstar_mem.1]
    obtain ⟨q, ⟨hqK, hq_notC⟩, hq_supp⟩ := exists_mem_pos_ball_of_σ_pos hK_diff_pos
    rw [mem_openSphericalCap] at hp_open
    rw [mem_closedSphericalCap] at hq_notC; push Not at hq_notC
    have hpq_ne : (p : E3) - (q : E3) ≠ 0 := fun h0 ↦ by
      have := sub_eq_zero.mp h0; rw [this] at hp_open; linarith
    have ha_norm_pos : 0 < ‖(p : E3) - (q : E3)‖ := norm_pos_iff.mpr hpq_ne
    set a : S2 := ⟨‖(p : E3) - (q : E3)‖⁻¹ • ((p : E3) - (q : E3)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ ha_norm_pos.ne']⟩
    have hae_pos : 0 < ⟪(a : E3), (e : E3)⟫ := by
      change 0 < ⟪‖(p : E3) - (q : E3)‖⁻¹ • ((p : E3) - (q : E3)), (e : E3)⟫
      rw [real_inner_smul_left, inner_sub_left]
      exact mul_pos (inv_pos.mpr ha_norm_pos) (sub_pos.mpr (lt_trans hq_notC hp_open))
    have hqa : ⟪(q : E3), (a : E3)⟫ = -(‖(p : E3) - (q : E3)‖ / 2) := by
      have hnsq : ‖(p : E3) - (q : E3)‖ ^ 2 = 2 * (1 - ⟪(q : E3), (p : E3)⟫) := by
        have := dist_sq_unitSphere_eq q p; rw [dist_comm] at this
        simpa [Subtype.dist_eq, dist_eq_norm] using this
      have hqpq : ⟪(q : E3), (p : E3) - (q : E3)⟫ = -(‖(p : E3) - (q : E3)‖ ^ 2 / 2) := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q.2, one_pow]
        linarith
      change ⟪(q : E3), ‖(p : E3) - (q : E3)‖⁻¹ • ((p : E3) - (q : E3))⟫ = _
      rw [real_inner_smul_right, hqpq]; field_simp [ha_norm_pos.ne']
    have hrefl_q : sphereReflect a q = p := by
      ext1; rw [coe_sphereReflect, hqa]
      change (q : E3) - (2 * -(‖(p : E3) - (q : E3)‖ / 2)) •
        (‖(p : E3) - (q : E3)‖⁻¹ • ((p : E3) - (q : E3))) = (p : E3)
      rw [smul_smul, show 2 * -(‖(p : E3) - (q : E3)‖ / 2) * ‖(p : E3) - (q : E3)‖⁻¹ = -1 by
        field_simp [ha_norm_pos.ne'], neg_one_smul, sub_neg_eq_add, add_sub_cancel]
    have hq_Hneg : q ∈ openHemisphere (-(a : E3)) := by
      rw [mem_openHemisphere, inner_neg_right, hqa]; linarith
    obtain ⟨δ₁, hδ₁_pos, hball_q_Hneg⟩ :=
      isOpen_iff.mp (isOpen_openHemisphere (-(a : E3))) q hq_Hneg
    set δ : ℝ := min ρ δ₁; set B : Set S2 := ((Kstar : Set S2) \ C) ∩ ball q δ
    have hB_pos : 0 < σ B := hq_supp δ (lt_min hρ_pos hδ₁_pos)
    have hB_meas : MeasurableSet B := (hKstar_meas.diff hC_meas).inter isOpen_ball.measurableSet
    let P_set : Set S2 := polarize a (Kstar : Set S2)
    let P : TopologicalSpace.NonemptyCompacts S2 :=
      ⟨⟨P_set, (isClosed_polarize a Kstar.isCompact.isClosed).isCompact⟩,
        polarize_nonempty a Kstar.nonempty⟩
    have hP_mem : P ∈ ℱ := ⟨by
      have heq : fArea P = fArea Kstar := by simp [fArea, P, P_set, σ_polarize a hKstar_meas]
      rw [heq]; exact hKstar_mem.1, (ENNReal.toReal_mono (σ_ne_top _)
        (σ_openSphericalThickening_polarize_le a (Kstar : Set S2) ε)).trans hKstar_mem.2⟩
    set Hpos : Set S2 := openHemisphere (a : E3); set Hneg : Set S2 := openHemisphere (-(a : E3))
    set X₁ : Set S2 := ((Kstar : Set S2) ∩ C) ∩ Hpos
    set X₂ : Set S2 := sphereReflect a '' (((Kstar : Set S2) ∩ C) ∩ Hneg)
    set X₃ : Set S2 := sphereReflect a '' B
    have hX₂_meas : MeasurableSet X₂ := by
      dsimp only [X₂]; rw [sphereReflect_image_eq_preimage]
      exact ((hKstar_meas.inter hC_meas).inter
        (isOpen_openHemisphere _).measurableSet).preimage (continuous_sphereReflect a).measurable
    have hX₃_meas : MeasurableSet X₃ := by
      dsimp only [X₃]; rw [sphereReflect_image_eq_preimage]
      exact hB_meas.preimage (continuous_sphereReflect a).measurable
    have hX₁_sub : X₁ ⊆ (P_set ∩ C) ∩ Hpos := fun _ ⟨⟨hxK, hxC⟩, hxH⟩ ↦
      ⟨⟨Or.inl ⟨Or.inl hxK, mem_closedHemisphere.mpr (le_of_lt (mem_openHemisphere.mp hxH))⟩, hxC⟩,
        hxH⟩
    have hX₂_sub : X₂ ⊆ (P_set ∩ C) ∩ Hpos := by
      rintro y ⟨x, ⟨⟨hxK, hxC⟩, hxH⟩, rfl⟩; rw [mem_openHemisphere, inner_neg_right] at hxH
      have hpos_y : 0 < ⟪(sphereReflect a x : E3), (a : E3)⟫ := by
        rw [inner_sphereReflect_self]; linarith
      have hyC : sphereReflect a x ∈ C := by
        rw [mem_closedSphericalCap] at hxC ⊢
        rw [real_inner_comm, inner_sphereReflect_right, real_inner_comm (x : E3) (e : E3),
          real_inner_comm (a : E3) (e : E3)]; nlinarith
      exact ⟨⟨Or.inl ⟨Or.inr ⟨x, hxK, rfl⟩, mem_closedHemisphere.mpr hpos_y.le⟩, hyC⟩,
        mem_openHemisphere.mpr hpos_y⟩
    have hX₃_sub_p : X₃ ⊆ openSphericalCap (e : E3) (Real.cos r) \ (Kstar : Set S2) := by
      rintro y ⟨x, ⟨_, hxb⟩, rfl⟩; refine hball_p ?_; change dist (sphereReflect a x) p < ρ
      rw [← hrefl_q, dist_sphereReflect]; exact lt_of_lt_of_le hxb (min_le_left _ _)
    have hX₃_sub : X₃ ⊆ (P_set ∩ C) ∩ Hpos := by
      rintro y ⟨x, hxB, rfl⟩
      have hxH : x ∈ Hneg := hball_q_Hneg (mem_ball.mpr
        (lt_of_lt_of_le (mem_ball.mp hxB.2) (min_le_right _ _)))
      rw [mem_openHemisphere, inner_neg_right] at hxH
      have hpos_y : 0 < ⟪(sphereReflect a x : E3), (a : E3)⟫ := by
        rw [inner_sphereReflect_self]; linarith
      exact ⟨⟨Or.inl ⟨Or.inr ⟨x, hxB.1.1, rfl⟩, mem_closedHemisphere.mpr hpos_y.le⟩,
        openSphericalCap_subset_closedSphericalCap _ _ (hX₃_sub_p ⟨x, hxB, rfl⟩).1⟩,
        mem_openHemisphere.mpr hpos_y⟩
    have hdisj_X₃ : Disjoint (X₁ ∪ X₂) X₃ := disjoint_left.mpr fun y hy12 hy3 ↦ by
      rcases hy12 with hy1 | ⟨x₁, ⟨⟨_, hx₁C⟩, _⟩, rfl⟩
      · exact (hX₃_sub_p hy3).2 hy1.1.1
      · rcases hy3 with ⟨x₂, ⟨⟨_, hx₂nC⟩, _⟩, heq⟩
        exact hx₂nC ((sphereReflect a).injective heq ▸ hx₁C)
    have hneg_sub : sphereReflect a '' (X₁ ∩ X₂) ⊆ (P_set ∩ C) ∩ Hneg := by
      rintro z ⟨y, ⟨hy1, ⟨x, hx, rfl⟩⟩, rfl⟩; rw [sphereReflect_involutive]
      exact ⟨⟨Or.inr ⟨⟨hx.1.1, ⟨sphereReflect a x, hy1.1.1, sphereReflect_involutive a x⟩⟩,
        mem_closedHemisphere.mpr (le_of_lt (mem_openHemisphere.mp hx.2))⟩, hx.1.2⟩, hx.2⟩
    have hstrict : σ ((Kstar : Set S2) ∩ C) + σ B ≤ σ (P_set ∩ C) := by
      rw [σ_split_hemispheres a
          ((isClosed_polarize a Kstar.isCompact.isClosed).measurableSet.inter hC_meas),
        σ_split_hemispheres a (hKstar_meas.inter hC_meas)]
      calc σ X₁ + σ (((Kstar : Set S2) ∩ C) ∩ Hneg) + σ B
          = (σ X₁ + σ X₂) + σ X₃ := by rw [σ_image_sphereReflect a, σ_image_sphereReflect a]
        _ = (σ (X₁ ∪ X₂) + σ X₃) + σ (X₁ ∩ X₂) := by
            rw [← measure_union_add_inter X₁ hX₂_meas, add_right_comm]
        _ ≤ σ ((P_set ∩ C) ∩ Hpos) + σ ((P_set ∩ C) ∩ Hneg) := add_le_add
            (by rw [← measure_union hdisj_X₃ hX₃_meas]
                exact measure_mono (union_subset (union_subset hX₁_sub hX₂_sub) hX₃_sub))
            (by rw [← σ_image_sphereReflect a (X₁ ∩ X₂)]; exact measure_mono hneg_sub)
    have hP_gt : fCap Kstar < fCap P := by
      have hreal := ENNReal.toReal_mono (σ_ne_top _) hstrict
      rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)] at hreal
      change (σ ((Kstar : Set S2) ∩ C)).toReal < (σ (P_set ∩ C)).toReal
      linarith [ENNReal.toReal_pos hB_pos.ne' (σ_ne_top B)]
    exact not_lt.mpr (hKstar_max hP_mem) hP_gt
  have hopen_sub : openSphericalCap (e : E3) (Real.cos r) ⊆ (Kstar : Set S2) := by
    by_contra hnot
    have hC_diff_pos : 0 < σ (C \ (Kstar : Set S2)) :=
      lt_of_lt_of_le (σ_pos_of_isOpen_nonempty
        ((isOpen_openSphericalCap _ _).sdiff Kstar.isCompact.isClosed) (sdiff_nonempty.mpr hnot))
        (measure_mono (sdiff_subset_sdiff_left (openSphericalCap_subset_closedSphericalCap _ _)))
    have hadd := measure_sdiff_add_inter (μ := σ) (s := C) (t := (Kstar : Set S2))
      Kstar.isCompact.isClosed.measurableSet
    rw [inter_comm] at hadd; have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _), hC_area,
      ENNReal.toReal_ofReal hA_pos.le] at hreal
    linarith [ENNReal.toReal_pos hC_diff_pos.ne' (σ_ne_top _)]
  have hcap_thick : openSphericalCap (e : E3) (Real.cos (r + ε)) ⊆
      openSphericalThickening (Kstar : Set S2) ε := by
    intro x hx
    have hx_lt := (sphericalDist_lt_iff_mem_openCap e x (by linarith) hrε).2 hx
    by_cases hxr : sphericalDist x e < r
    · exact ⟨x, hopen_sub ((sphericalDist_lt_iff_mem_openCap e x hr0.le hrpi.le).1 hxr),
        by rw [sphericalDist_self]; exact hε0⟩
    · push Not at hxr
      have hx_ne_neg : e ≠ -x := fun hneg ↦ by
        have h1 : sphericalDist x e = Real.pi := by
          rw [sphericalDist_comm, hneg, sphericalDist_neg_left, sphericalDist_self, sub_zero]
        linarith
      set d : ℝ := sphericalDist x e; have hd_pos : 0 < d := lt_of_lt_of_le hr0 hxr
      set r' : ℝ := (r + max 0 (d - ε)) / 2
      have hr'_pos : 0 < r' := by dsimp only [r']; linarith [le_max_left 0 (d - ε)]
      have hr'_lt_r : r' < r := by dsimp only [r']; linarith [max_lt hr0 (by linarith : d - ε < r)]
      have hd_sub_lt : d - r' < ε := by dsimp only [r']; linarith [le_max_right 0 (d - ε)]
      set y : S2 := slerp e x (r' / d)
      have harccos_eq : Real.arccos ⟪(e : E3), (x : E3)⟫ = d := by
        rw [← sphericalDist_def, sphericalDist_comm]
      refine ⟨y, hopen_sub (by
        rw [mem_openSphericalCap, inner_slerp_left hx_ne_neg, harccos_eq,
          div_mul_cancel₀ r' hd_pos.ne']
        exact Real.strictAntiOn_cos ⟨hr'_pos.le, by linarith⟩ ⟨hr0.le, hrpi.le⟩ hr'_lt_r), ?_⟩
      rw [sphericalDist_def, real_inner_comm, inner_slerp_right hx_ne_neg, harccos_eq,
        show (1 - r' / d) * d = d - r' by rw [sub_mul, one_mul, div_mul_cancel₀ r' hd_pos.ne'],
        Real.arccos_cos (by linarith) (by linarith)]
      exact hd_sub_lt
  have hfinal_enn : σ (openSphericalCap (e : E3) (Real.cos (r + ε))) ≤
      σ (openSphericalThickening K ε) := by
    rw [← ENNReal.toReal_le_toReal (σ_ne_top _) (σ_ne_top _)]
    exact (ENNReal.toReal_mono (σ_ne_top _) (measure_mono hcap_thick)).trans hKstar_mem.2
  calc ENNReal.ofReal (2 * Real.pi * (1 - Real.cos (r + ε)))
      = σ (openSphericalCap (e : E3) (Real.cos (r + ε))) :=
        (σ_openCap_fin3 e (by linarith) hrε).symm
    _ ≤ σ (openSphericalThickening K ε) := hfinal_enn
    _ ≤ σ (sphericalThickening K ε) :=
      measure_mono (openSphericalThickening_subset_sphericalThickening K ε)

/-! ### Part 4: Closed 1-Lipschitz Curve Tube Bound and Nullness -/

private lemma measure_biUnion_range_le_telescoping (B : ℕ → Set S2) (n : ℕ) :
    σ (⋃ k ∈ Finset.range (n + 1), B k) ≤
      σ (B 0) + ∑ k ∈ Finset.range n, σ (B (k + 1) \ B k) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hunion : (⋃ k ∈ Finset.range (m + 2), B k) ⊆
        (⋃ k ∈ Finset.range (m + 1), B k) ∪ (B (m + 1) \ B m) := by
      intro x hx; rcases mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩; rw [Finset.mem_range] at hk
      by_cases hkm : k < m + 1
      · exact Or.inl (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkm, hxk⟩)
      · have hkeq : k = m + 1 := by omega
        subst hkeq; by_cases hxm : x ∈ B m
        · exact Or.inl (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hxm⟩)
        · exact Or.inr ⟨hxk, hxm⟩
    calc σ (⋃ k ∈ Finset.range (m + 2), B k)
        ≤ σ (⋃ k ∈ Finset.range (m + 1), B k) + σ (B (m + 1) \ B m) :=
          (measure_mono hunion).trans (measure_union_le _ _)
      _ ≤ σ (B 0) + ∑ k ∈ Finset.range (m + 1), σ (B (k + 1) \ B k) := by
          rw [Finset.sum_range_succ, ← add_assoc]; exact add_le_add ih (le_refl _)

/-- Tube-area upper bound for a closed 1-Lipschitz spherical curve on `S²`: the geodesic
`ε`-thickening (`0 < ε < π / 2`) of the image `η '' [0, L]` has surface measure at most
`2 * L * sin ε + 2 * π * (1 - cos ε)`. -/
theorem toSphere_volume_sphericalThickening_curve_le
    {L : ℝ} (hL : 0 ≤ L) {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L)
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (sphericalThickening (η '' Set.Icc 0 L) ε) ≤
      ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)) := by
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · have hEq : sphericalThickening (η '' Icc 0 0) ε = closedSphericalCap (η 0 : E3) (Real.cos ε) :=
      by ext x; simp only [mem_sphericalThickening_iff, Icc_self, image_singleton,
          mem_singleton_iff, exists_eq_left]
         exact sphericalDist_le_iff_mem_closedCap (η 0) x hε0.le (by linarith)
    rw [hEq, show σ _ = _ from σ_closedCap_fin3 (η 0) hε0.le (by linarith)]
    ring_nf; exact le_refl _
  let f : ℕ → ℝ≥0∞ := fun N ↦ ENNReal.ofReal
    (2 * L * Real.sin (ε + L / (N : ℝ)) + 2 * Real.pi * (1 - Real.cos (ε + L / (N : ℝ))))
  have htend : Tendsto f atTop
      (𝓝 (ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)))) := by
    have hδ : Tendsto (fun N : ℕ ↦ ε + L / (N : ℝ)) atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (Real.continuous_sin.continuousAt.tendsto.comp hδ)).add
        (tendsto_const_nhds.mul
          (tendsto_const_nhds.sub (Real.continuous_cos.continuousAt.tendsto.comp hδ))))
  have hev : ∀ᶠ N : ℕ in atTop, σ (sphericalThickening (η '' Icc 0 L) ε) ≤ f N := by
    set N₀ : ℕ := ⌊L / (Real.pi / 2 - ε)⌋₊ + 1
    have hN₀ : L / (Real.pi / 2 - ε) < (N₀ : ℝ) := by
      dsimp only [N₀]; push_cast; exact Nat.lt_floor_add_one (L / (Real.pi / 2 - ε))
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with N hN
    have hN_ge1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN_ge1
    have hN_gt : L / (Real.pi / 2 - ε) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    set δ : ℝ := ε + L / (N : ℝ); have hδ_pos : 0 < δ := by positivity
    have hδ_lt : δ < Real.pi / 2 := by
      have h1 : L / (N : ℝ) < Real.pi / 2 - ε :=
        (div_lt_iff₀ hN_pos).mpr (by linarith [(div_lt_iff₀ (sub_pos.mpr hεpi)).mp hN_gt])
      linarith
    let x : ℕ → S2 := fun k ↦ η ((k : ℝ) * L / (N : ℝ))
    let B : ℕ → Set S2 := fun k ↦ closedSphericalCap (x k : E3) (Real.cos δ)
    have hgrid_mem : ∀ j ≤ N, (j : ℝ) * L / (N : ℝ) ∈ Icc 0 L := fun j hj ↦
      ⟨by positivity, (div_le_iff₀ hN_pos).mpr (by
        have : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj
        nlinarith)⟩
    have hcov : sphericalThickening (η '' Icc 0 L) ε ⊆ ⋃ k ∈ Finset.range N, B k := by
      rintro p ⟨_, ⟨t, ⟨ht0, htL⟩, rfl⟩, hpt⟩
      by_cases ht_eq : t = L
      · refine mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        rw [← sphericalDist_le_iff_mem_closedCap (x 0) p hδ_pos.le (by linarith),
          show x 0 = η L by simp [x, hclosed], ← ht_eq]
        exact hpt.trans (by linarith [div_pos hL_pos hN_pos])
      · set k : ℕ := ⌊t * (N : ℝ) / L⌋₊
        have hk_lt : k < N := by
          rw [Nat.floor_lt (by positivity), div_lt_iff₀ hL_pos]
          nlinarith [lt_of_le_of_ne htL ht_eq]
        have hstep : |t - (k : ℝ) * L / (N : ℝ)| ≤ L / (N : ℝ) := by
          have h1 : (k : ℝ) * L / (N : ℝ) ≤ t := (div_le_iff₀ hN_pos).mpr (by
            linarith [(le_div_iff₀ hL_pos).mp (Nat.floor_le (by positivity : 0 ≤ t * (N : ℝ) / L))])
          have h2 : t < ((k : ℝ) + 1) * L / (N : ℝ) := (lt_div_iff₀ hN_pos).mpr (by
            linarith [(div_lt_iff₀ hL_pos).mp (Nat.lt_floor_add_one (t * (N : ℝ) / L))])
          rw [abs_of_nonneg (by linarith)]
          have : ((k : ℝ) + 1) * L / (N : ℝ) - (k : ℝ) * L / (N : ℝ) = L / (N : ℝ) := by ring
          linarith
        refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
        rw [← sphericalDist_le_iff_mem_closedCap (x k) p hδ_pos.le (by linarith)]
        exact (sphericalDist_triangle p (η t) (x k)).trans
          (by linarith [(hlip t ⟨ht0, htL⟩ _ (hgrid_mem k hk_lt.le)).trans hstep])
    have htele := measure_biUnion_range_le_telescoping B (N - 1)
    rw [Nat.sub_add_cancel hN_ge1] at htele
    have hsin_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ_pos.le (by linarith)
    have hcresc : ∀ k ∈ Finset.range (N - 1),
        σ (B (k + 1) \ B k) ≤ ENNReal.ofReal (2 * Real.sin δ * (L / (N : ℝ))) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hdist_k : sphericalDist (x k) (x (k + 1)) ≤ L / (N : ℝ) := by
        have hdiff : |(k : ℝ) * L / (N : ℝ) - ((k + 1 : ℕ) : ℝ) * L / (N : ℝ)| = L / (N : ℝ) := by
          push_cast
          rw [show (k : ℝ) * L / (N : ℝ) - ((k : ℝ) + 1) * L / (N : ℝ) = -(L / (N : ℝ)) by ring,
            abs_neg, abs_of_pos (div_pos hL_pos hN_pos)]
        exact (hlip _ (hgrid_mem k (by omega)) _ (hgrid_mem (k + 1) (by omega))).trans hdiff.le
      exact (toSphere_volume_closedSphericalCap_sdiff_le (x k) (x (k + 1)) hδ_pos hδ_lt).trans
        (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hsum_le : ∑ k ∈ Finset.range (N - 1), σ (B (k + 1) \ B k) ≤
        ENNReal.ofReal (2 * L * Real.sin δ) := by
      calc ∑ k ∈ Finset.range (N - 1), σ (B (k + 1) \ B k)
          ≤ ∑ _k ∈ Finset.range (N - 1), ENNReal.ofReal (2 * Real.sin δ * (L / (N : ℝ))) :=
            Finset.sum_le_sum hcresc
        _ = ((N - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sin δ * (L / (N : ℝ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (2 * Real.sin δ * (L / (N : ℝ))) := by
            gcongr; exact Nat.sub_le N 1
        _ = ENNReal.ofReal ((N : ℝ) * (2 * Real.sin δ * (L / (N : ℝ)))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ = ENNReal.ofReal (2 * L * Real.sin δ) := by congr 1; field_simp [hN_pos.ne']
    calc σ (sphericalThickening (η '' Icc 0 L) ε)
        ≤ σ (B 0) + ∑ k ∈ Finset.range (N - 1), σ (B (k + 1) \ B k) :=
          (measure_mono hcov).trans htele
      _ ≤ ENNReal.ofReal (2 * Real.pi * (1 - Real.cos δ)) +
            ENNReal.ofReal (2 * L * Real.sin δ) := by
          rw [σ_closedCap_fin3 (x 0) hδ_pos.le (by linarith)]
          exact add_le_add (le_refl _) hsum_le
      _ = f N := by
          dsimp only [f]
          rw [← ENNReal.ofReal_add (by nlinarith [Real.cos_le_one δ, Real.pi_pos]) (by positivity)]
          congr 1; ring
  exact ge_of_tendsto htend hev

/-- Every closed 1-Lipschitz spherical curve on `S²` has surface measure `0`. -/
theorem toSphere_volume_lipschitz_curve_eq_zero
    {L : ℝ} (hL : 0 ≤ L) {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L)
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (η '' Set.Icc 0 L) = 0 := by
  have htend : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Continuous (fun ε : ℝ ↦
        ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε))) :=
      ENNReal.continuous_ofReal.comp ((continuous_const.mul Real.continuous_sin).add
        (continuous_const.mul (continuous_const.sub Real.continuous_cos)))
    have hval : ENNReal.ofReal (2 * L * Real.sin 0 + 2 * Real.pi * (1 - Real.cos 0)) = 0 := by simp
    conv_rhs => rw [← hval]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      σ (η '' Icc 0 L) ≤ ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)) := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with ε hε
    exact (measure_mono (subset_sphericalThickening hε.1.le)).trans
      (toSphere_volume_sphericalThickening_curve_le hL hclosed hlip hε.1 hε.2)
  exact le_antisymm (ge_of_tendsto htend hev) zero_le

/-! ### Part 5: General Spherical Isoperimetric Inequality on `S²` -/

private lemma sphericalThickening_sdiff_subset_frontier {K : Set S2} (hK : IsClosed K)
    {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    sphericalThickening K ε \ K ⊆ sphericalThickening (frontier K) ε := by
  rintro x ⟨⟨y, hyK, hxy⟩, hxK⟩
  have hyx_ne : y ≠ -x := fun hneg ↦ by
    have h1 : sphericalDist x y = Real.pi := by
      rw [hneg, sphericalDist_neg_right, sphericalDist_self, sub_zero]
    linarith
  let γ : ℝ → S2 := fun t ↦ slerp y x t
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (continuousAt_slerp hyx_ne t).comp (f := fun s : ℝ ↦ (y, x, s))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  set T : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' K
  have hT_closed : IsClosed T := isClosed_Icc.inter (hK.preimage hγ_cont)
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_refl 0, zero_le_one⟩, by simpa [γ, slerp_zero] using hyK⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  set t₀ : ℝ := sSup T; have ht₀_mem : t₀ ∈ T := hT_closed.csSup_mem ⟨0, h0T⟩ hT_bdd
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun heq ↦ by
    have h1K : γ 1 ∈ K := heq ▸ ht₀_mem.2
    rw [show γ 1 = x from slerp_one hyx_ne] at h1K; exact hxK h1K
  have hγt₀_fr : γ t₀ ∈ frontier K := by
    refine ⟨subset_closure ht₀_mem.2, fun hint ↦ ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (hγ_cont.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hint))
    set t₁ : ℝ := min (t₀ + δ / 2) 1; have ht₀_lt_t₁ : t₀ < t₁ := lt_min (by linarith) ht₀_lt1
    have ht₁_ball : t₁ ∈ ball t₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
      linarith [min_le_left (t₀ + δ / 2) 1]
    exact not_lt.mpr (le_csSup hT_bdd ⟨⟨le_trans ht₀_mem.1.1 ht₀_lt_t₁.le, min_le_right _ _⟩,
      hball ht₁_ball⟩) ht₀_lt_t₁
  refine ⟨γ t₀, hγt₀_fr, ?_⟩
  rw [sphericalDist_def, real_inner_comm, inner_slerp_right hyx_ne,
    show Real.arccos ⟪(y : E3), (x : E3)⟫ = sphericalDist x y by
      rw [← sphericalDist_def, sphericalDist_comm]]
  have hprod0 : 0 ≤ (1 - t₀) * sphericalDist x y :=
    mul_nonneg (sub_nonneg.mpr ht₀_mem.1.2) (sphericalDist_nonneg x y)
  have hprod_le : (1 - t₀) * sphericalDist x y ≤ sphericalDist x y :=
    mul_le_of_le_one_left (sphericalDist_nonneg x y) (by linarith [ht₀_mem.1.1])
  rw [Real.arccos_cos hprod0 (hprod_le.trans (by linarith))]; exact hprod_le.trans hxy

private lemma σ_thickening_sdiff_ge {K : Set S2} (hK : IsClosed K) {r ε : ℝ}
    (hr0 : 0 < r) (hε0 : 0 < ε) (hrε : r + ε ≤ Real.pi)
    (hA : σ K = ENNReal.ofReal (2 * Real.pi * (1 - Real.cos r))) :
    2 * Real.pi * (Real.cos r - Real.cos (r + ε)) ≤ (σ (sphericalThickening K ε \ K)).toReal := by
  have hBM := toSphere_volume_sphericalThickening_ge hK hr0 hε0 hrε hA
  have hsplit : σ (sphericalThickening K ε) = σ K + σ (sphericalThickening K ε \ K) := by
    rw [add_comm, ← measure_union disjoint_sdiff_self_left hK.measurableSet,
      sdiff_union_of_subset (subset_sphericalThickening hε0.le)]
  rw [show σ (sphericalThickening K ε) = _ from hsplit, hA] at hBM
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, σ_ne_top _⟩) hBM
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (σ_ne_top _),
    ENNReal.toReal_ofReal (by nlinarith [Real.cos_le_one (r + ε), Real.pi_pos]),
    ENNReal.toReal_ofReal (by nlinarith [Real.cos_le_one r, Real.pi_pos])] at h1; linarith

/-- General spherical isoperimetric inequality on `S²`: if `D ⊆ S²` is open and its frontier is
covered by a closed 1-Lipschitz curve of length `L`, then `4π A - A² ≤ L²`, where `A` is the
surface area of `D`. -/
theorem spherical_isoperimetric_ineq_of_frontier_subset_lipschitz
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hopen : IsOpen D)
    {L : ℝ} (hL : 0 ≤ L) {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L)
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D ⊆ η '' Set.Icc 0 L) :
    let A : ℝ :=
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere D).toReal
    4 * Real.pi * A - A ^ 2 ≤ L ^ 2 := by
  intro A
  have hA_le : A ≤ 4 * Real.pi := by
    have := ENNReal.toReal_mono (σ_ne_top _) (measure_mono (subset_univ D))
    rwa [toSphere_volume_univ_fin3_toReal] at this
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ A) with hA0 | hA_pos
  · have hA0' : A = 0 := hA0.symm; rw [hA0']; nlinarith
  rcases eq_or_lt_of_le hA_le with hA4pi | hA_lt
  · rw [hA4pi]; nlinarith
  have hfr_zero : σ (frontier D) = 0 :=
    measure_mono_null hfr (toSphere_volume_lipschitz_curve_eq_zero hL hclosed hlip)
  set K₁ : Set S2 := closure D; set K₂ : Set S2 := Dᶜ
  have hK₂_closed : IsClosed K₂ := hopen.isClosed_compl
  have hK₁_area : σ K₁ = ENNReal.ofReal A := by
    have h1 : σ K₁ = σ D := le_antisymm (by
      dsimp only [K₁]; rw [closure_eq_self_union_frontier]
      exact (measure_union_le _ _).trans (by rw [hfr_zero, add_zero])) (measure_mono subset_closure)
    rw [h1, ENNReal.ofReal_toReal (σ_ne_top _)]
  have hK₂_area : σ K₂ = ENNReal.ofReal (4 * Real.pi - A) := by
    have hadd : σ D + σ K₂ = σ univ := by
      rw [← measure_union disjoint_compl_right hK₂_closed.measurableSet, union_compl_self]
    have hreal := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _), toSphere_volume_univ_fin3_toReal] at hreal
    rw [← ENNReal.ofReal_toReal (σ_ne_top K₂)]; congr 1; linarith
  set r : ℝ := Real.arccos (1 - A / (2 * Real.pi))
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have ht_gt : -1 < 1 - A / (2 * Real.pi) := by
    linarith [(div_lt_iff₀ h2pi_pos).mpr (by linarith : A < 2 * (2 * Real.pi))]
  have ht_lt : 1 - A / (2 * Real.pi) < 1 := by linarith [div_pos hA_pos h2pi_pos]
  have hr_pos : 0 < r := Real.arccos_pos.mpr ht_lt
  have hr_lt_pi : r < Real.pi := Real.arccos_lt_pi.mpr ht_gt
  have hcosr : Real.cos r = 1 - A / (2 * Real.pi) := Real.cos_arccos ht_gt.le ht_lt.le
  have hA_eq : A = 2 * Real.pi * (1 - Real.cos r) := by
    rw [hcosr]; field_simp [Real.pi_pos.ne']; ring
  have hA2_eq : 4 * Real.pi - A = 2 * Real.pi * (1 - Real.cos (Real.pi - r)) := by
    rw [Real.cos_pi_sub, hcosr]; field_simp [Real.pi_pos.ne']; ring
  have hsinr_nn : 0 ≤ Real.sin r := Real.sin_nonneg_of_nonneg_of_le_pi hr_pos.le hr_lt_pi.le
  have hlin : 2 * Real.pi * Real.sin r ≤ L := by
    have htend : Tendsto (fun ε : ℝ ↦ L + Real.pi * (Real.sin ε / (1 + Real.cos ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 L) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ L + Real.pi * (Real.sin ε / (1 + Real.cos ε))) 0 :=
        continuousAt_const.add (continuousAt_const.mul (Real.continuous_sin.continuousAt.div
          (continuousAt_const.add Real.continuous_cos.continuousAt) (by norm_num)))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hbound_pos : 0 < min (min (Real.pi / 2) (Real.pi - r)) r :=
      lt_min (lt_min (half_pos Real.pi_pos) (sub_pos.mpr hr_lt_pi)) hr_pos
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hbound_pos] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεpi : ε < Real.pi / 2 :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hdiff1 := σ_thickening_sdiff_ge isClosed_closure hr_pos hε0
      (by linarith [lt_of_lt_of_le hε.2 (le_trans (min_le_left _ _) (min_le_right _ _))])
      (by rw [hK₁_area, hA_eq])
    have hdiff2 := σ_thickening_sdiff_ge hK₂_closed (sub_pos.mpr hr_lt_pi) hε0
      (by linarith [lt_of_lt_of_le hε.2 (min_le_right _ _)]) (by rw [hK₂_area, hA2_eq])
    have hdisj : Disjoint (sphericalThickening K₁ ε \ K₁) (sphericalThickening K₂ ε \ K₂) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 (subset_closure (not_not.mp hx2.2))
    have hsum_tube : σ (sphericalThickening K₁ ε \ K₁) + σ (sphericalThickening K₂ ε \ K₂) ≤
        ENNReal.ofReal (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)) := by
      rw [← measure_union hdisj
        ((measurableSet_sphericalThickening_of_isCompact hK₂_closed.isCompact ε).diff
          hK₂_closed.measurableSet)]
      exact (measure_mono (union_subset
        ((sphericalThickening_sdiff_subset_frontier isClosed_closure hε0 hεpi).trans
          (sphericalThickening_mono (frontier_closure_subset.trans hfr) (le_refl _)))
        ((sphericalThickening_sdiff_subset_frontier hK₂_closed hε0 hεpi).trans
          (sphericalThickening_mono ((frontier_compl D).le.trans hfr) (le_refl _))))).trans
        (toSphere_volume_sphericalThickening_curve_le hL hclosed hlip hε0 hεpi)
    have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
    have hsum_real : 4 * Real.pi * Real.sin r * Real.sin ε ≤
        2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε) := by
      have htrig : 2 * Real.pi * (Real.cos r - Real.cos (r + ε)) +
          2 * Real.pi * (Real.cos (Real.pi - r) - Real.cos (Real.pi - r + ε)) =
          4 * Real.pi * Real.sin r * Real.sin ε := by
        rw [Real.cos_add, Real.cos_add, Real.cos_pi_sub, Real.sin_pi_sub]; ring
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_tube
      rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _),
        ENNReal.toReal_ofReal (by nlinarith [Real.cos_le_one ε, Real.pi_pos])] at htr; linarith
    have h1cos : (1 - Real.cos ε) / Real.sin ε = Real.sin ε / (1 + Real.cos ε) := by
      rw [div_eq_div_iff hsin_pos.ne' (by linarith)]; nlinarith [Real.sin_sq_add_cos_sq ε]
    rw [← h1cos, show L + Real.pi * ((1 - Real.cos ε) / Real.sin ε) =
      (2 * L * Real.sin ε + 2 * Real.pi * (1 - Real.cos ε)) / (2 * Real.sin ε) by
      field_simp [hsin_pos.ne']]
    exact (le_div_iff₀ (by positivity : 0 < 2 * Real.sin ε)).mpr (by linarith)
  have h2pi_nn : 0 ≤ 2 * Real.pi * Real.sin r := by positivity
  have hsq : (2 * Real.pi * Real.sin r) ^ 2 ≤ L ^ 2 := by nlinarith
  have hlhs : (2 * Real.pi * Real.sin r) ^ 2 = 4 * Real.pi * A - A ^ 2 := by
    have hsin2 : Real.sin r ^ 2 = 1 - Real.cos r ^ 2 := by linarith [Real.sin_sq_add_cos_sq r]
    calc (2 * Real.pi * Real.sin r) ^ 2 = 4 * Real.pi ^ 2 * Real.sin r ^ 2 := by ring
      _ = 4 * Real.pi ^ 2 * (1 - (1 - A / (2 * Real.pi)) ^ 2) := by rw [hsin2, hcosr]
      _ = 4 * Real.pi * A - A ^ 2 := by field_simp [Real.pi_pos.ne']; ring
  linarith

end PaperLib.InnerProductGeometry
