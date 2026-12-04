module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import PaperLib.Geometry.Sphere.SphericalBrunnMinkowski
import PaperLib.Geometry.Sphere.SphericalConvexChord
import PaperLib.Geometry.Sphere.SphericalConvexSymmetry
import PaperLib.Geometry.Sphere.SphericalCurve.GaussBonnet
import PaperLib.Geometry.Sphere.Triangle
import PaperLib.Geometry.Sphere.TriangleMaxArea
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hinge-Perturbation Rigidity for Symmetric Spherical Isoperimetric Extremals

This module proves the hinge-perturbation rigidity inequality on the unit `2`-sphere
`S² ⊆ EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

* `PaperLib.InnerProductGeometry.inner_le_of_symmetric_isoperimetric_eq`: a reflection-symmetric
  open spherically convex isoperimetric extremal domain `D ⊆ S²` with area `< 2π` cannot have a
  frontier point `R` on one side of its symmetry great circle strictly closer to the
  symmetry-chord midpoint `Metric.slerp P Q (1 / 2)` than the chord endpoint `P`.

The proof decomposes the upper half `D₁ = D ∩ openHemisphere n_G` into the spherical triangle
`T = PQR` and two convex ears `E_PR`, `E_RQ`, applies a decreasing-angle hinge rotation around `R`
together with the spherical triangle excess monotonicity and continuity results from
`TriangleMaxArea` to strictly increase the area of `T` without increasing perimeter, doubles across
the new chord `PQ'`, and derives a contradiction against the spherical isoperimetric inequality from
`SphericalBrunnMinkowski`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Part 1: Sphere, Reflection, Basis, and Lipschitz Curve Utilities -/

private noncomputable def σ : Measure S2 := (volume : Measure E3).toSphere

private instance instIsFiniteMeasureσ : IsFiniteMeasure σ := ⟨by
  change (volume : Measure E3).toSphere Set.univ < ⊤
  rw [toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top⟩

private lemma σ_ne_top (s : Set S2) : σ s ≠ ⊤ := measure_ne_top σ s
private lemma norm_coe_s2 (x : S2) : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
private lemma inner_self_s2 (x : S2) : ⟪(x : E3), (x : E3)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_s2, one_pow]
private lemma inner_eq_cos_angle_s2 (x y : S2) :
    ⟪x.1, y.1⟫ = Real.cos (InnerProductGeometry.angle x.1 y.1) := by
  simpa [norm_coe_s2] using (InnerProductGeometry.cos_angle_mul_norm_mul_norm x.1 y.1).symm
private lemma sphereEquiv_eq_homeo (e : E3 ≃ₗᵢ[ℝ] E3) :
    (e.sphereEquiv 1 : S2 → S2) = e.sphereHomeomorph 1 := funext fun _ ↦ Subtype.ext (by simp)
private lemma image_closure_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    e.sphereEquiv 1 '' closure s = closure (e.sphereEquiv 1 '' s) :=
  sphereEquiv_eq_homeo e ▸ (e.sphereHomeomorph 1).image_closure s
private lemma image_frontier_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    e.sphereEquiv 1 '' frontier s = frontier (e.sphereEquiv 1 '' s) :=
  sphereEquiv_eq_homeo e ▸ (e.sphereHomeomorph 1).image_frontier s
private lemma isOpen_image_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) {s : Set S2} (hs : IsOpen s) :
    IsOpen (e.sphereEquiv 1 '' s) := sphereEquiv_eq_homeo e ▸ (e.sphereHomeomorph 1).isOpenMap _ hs
private lemma sphericalDist_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (x y : S2) :
    sphericalDist (e.sphereEquiv 1 x) (e.sphereEquiv 1 y) = sphericalDist x y := by
  simp [sphericalDist_def]
private lemma slerp_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) {x y : S2} (hxy : x ≠ -y) (lam : ℝ) :
    e.sphereEquiv 1 (slerp x y lam) = slerp (e.sphereEquiv 1 x) (e.sphereEquiv 1 y) lam := by
  have hxy' : e.sphereEquiv 1 x ≠ -(e.sphereEquiv 1 y) := fun h ↦ hxy (Subtype.ext (by
    have h0 : ((e.sphereEquiv 1 x : S2) : E3) = -((e.sphereEquiv 1 y : S2) : E3) :=
      congrArg Subtype.val h
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply,
      ← map_neg] at h0; exact e.injective h0))
  apply Subtype.ext; simp only [LinearIsometryEquiv.coe_sphereEquiv_apply, coe_slerp_of_ne_neg hxy,
    coe_slerp_of_ne_neg hxy', map_add, map_smul, LinearIsometryEquiv.inner_map_map]
private lemma refl_sphereEquiv_involutive (n : E3) (x : S2) :
    (Submodule.reflection (ℝ ∙ n)ᗮ).sphereEquiv 1
      ((Submodule.reflection (ℝ ∙ n)ᗮ).sphereEquiv 1 x) = x :=
  Subtype.ext (by simp [Submodule.reflection_reflection])
private lemma refl_eq_self_of_inner_eq_zero {n x : E3} (hx : ⟪n, x⟫ = 0) :
    Submodule.reflection (ℝ ∙ n)ᗮ x = x := Submodule.reflection_mem_subspace_eq_self
  (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rwa [real_inner_comm]))
private lemma inner_refl_self_left {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    ⟪Submodule.reflection (ℝ ∙ n)ᗮ x, n⟫ = -⟪x, n⟫ := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ n) x
  have hsp : (ℝ ∙ n).starProjection x = ⟪n, x⟫ • n := by
    simp [Submodule.starProjection_singleton, hn]
  have hrefl : Submodule.reflection (ℝ ∙ n)ᗮ x = x - (2 * ⟪n, x⟫) • n := by
    rw [hsp] at hsum; rw [Submodule.reflection_apply, eq_sub_of_add_eq' hsum]; module
  rw [hrefl, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
    mul_one, real_inner_comm x n]; ring

private lemma σ_split_hemispheres_toReal {s : Set S2} (hs : MeasurableSet s) {n : E3} (hn : n ≠ 0) :
    (σ (s ∩ openHemisphere n)).toReal + (σ (s ∩ openHemisphere (-n))).toReal = (σ s).toReal := by
  rw [← ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)]; congr 1
  let G : Set S2 := {x | ⟪x.1, n⟫ = 0}
  have hunion : s = (s ∩ openHemisphere n) ∪ (s ∩ openHemisphere (-n)) ∪ (s ∩ G) := by
    ext x; simp only [G, mem_union, mem_inter_iff, mem_openHemisphere, inner_neg_right]
    refine ⟨fun hx ↦ ?_, by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩
    rcases lt_trichotomy 0 ⟪x.1, n⟫ with h | h | h
    exacts [Or.inl (Or.inl ⟨hx, h⟩), Or.inr ⟨hx, h.symm⟩, Or.inl (Or.inr ⟨hx, neg_pos.mpr h⟩)]
  have hd1 : Disjoint (s ∩ openHemisphere n) (s ∩ openHemisphere (-n)) := disjoint_left.mpr
    fun x h1 h2 ↦ by have := mem_openHemisphere.mp h2.2; rw [inner_neg_right] at this
                     linarith [mem_openHemisphere.mp h1.2]
  have hd2 : Disjoint ((s ∩ openHemisphere n) ∪ (s ∩ openHemisphere (-n))) (s ∩ G) :=
    disjoint_left.mpr fun x h1 ⟨_, (h2 : ⟪x.1, n⟫ = 0)⟩ ↦ h1.elim
      (fun h ↦ by linarith [mem_openHemisphere.mp h.2])
      (fun h ↦ by have h' := mem_openHemisphere.mp h.2; rw [inner_neg_right] at h'; linarith)
  have hGm : MeasurableSet (s ∩ G) := hs.inter
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hGnull : σ (s ∩ G) = 0 :=
    measure_mono_null inter_subset_right (toSphere_volume_greatCircle_eq_zero hn)
  conv_rhs => rw [hunion]
  rw [measure_union hd2 hGm, hGnull, add_zero,
    measure_union hd1 (hs.inter (isOpen_openHemisphere _).measurableSet)]

private lemma dist_le_sphericalDist_s2 (x y : S2) : dist x y ≤ sphericalDist x y := by
  have hsq : dist x y ^ 2 = 2 * (1 - Real.cos (sphericalDist x y)) := by
    rw [dist_sq_unitSphere_eq, cos_sphericalDist]
  have h2 := Real.cos_two_mul (sphericalDist x y / 2)
  rw [show 2 * (sphericalDist x y / 2) = sphericalDist x y by ring] at h2
  have hsin : dist x y = 2 * Real.sin (sphericalDist x y / 2) := by
    have hnn : 0 ≤ Real.sin (sphericalDist x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [sphericalDist_nonneg x y]) (by linarith [sphericalDist_le_pi x y, Real.pi_pos])
    nlinarith [dist_nonneg (x := x) (y := y), Real.sin_sq_add_cos_sq (sphericalDist x y / 2)]
  rw [hsin]
  linarith [Real.sin_le (by linarith [sphericalDist_nonneg x y] : 0 ≤ sphericalDist x y / 2)]

private lemma continuousOn_of_sphericalDist_lip {a b : ℝ} {γ : ℝ → S2}
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, sphericalDist (γ s) (γ t) ≤ |s - t|) :
    ContinuousOn γ (Icc a b) :=
  (lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (dist_le_sphericalDist_s2 (γ s) (γ t)).trans (hlip s hs t ht) :
    LipschitzOnWith 1 γ (Icc a b)).continuousOn

private lemma lipschitz_glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f₁ f₂ : ℝ → S2}
    (h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, sphericalDist (f₁ s) (f₁ t) ≤ |s - t|)
    (h2 : ∀ s ∈ Icc b c, ∀ t ∈ Icc b c, sphericalDist (f₂ s) (f₂ t) ≤ |s - t|)
    (hglue : f₁ b = f₂ b) : ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      sphericalDist (if s ≤ b then f₁ s else f₂ s) (if t ≤ b then f₁ t else f₂ t) ≤ |s - t| := by
  intro s hs t ht; split_ifs with hsb htb htb
  · exact h1 s ⟨hs.1, hsb⟩ t ⟨ht.1, htb⟩
  · have := sphericalDist_triangle (f₁ s) (f₁ b) (f₂ t)
    have h₁ := h1 s ⟨hs.1, hsb⟩ b ⟨hab, le_rfl⟩
    have h₂ := h2 b ⟨le_rfl, hbc⟩ t ⟨by linarith, ht.2⟩
    rw [← hglue] at h₂; rw [abs_of_nonpos (by linarith)] at h₁ h₂ ⊢; linarith
  · have := sphericalDist_triangle (f₂ s) (f₂ b) (f₁ t)
    have h₁ := h2 s ⟨by linarith, hs.2⟩ b ⟨le_rfl, hbc⟩
    have h₂ := h1 b ⟨hab, le_rfl⟩ t ⟨ht.1, htb⟩
    rw [hglue] at h₂; rw [abs_of_nonneg (by linarith)] at h₁ h₂ ⊢; linarith
  · exact h2 s ⟨by linarith, hs.2⟩ t ⟨by linarith, ht.2⟩

private lemma lipschitz_rev {M : ℝ} {f : ℝ → S2}
    (hf : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, sphericalDist (f s) (f t) ≤ |s - t|) :
    ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, sphericalDist (f (M - s)) (f (M - t)) ≤ |s - t| := by
  intro s hs t ht
  have h := hf (M - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (M - t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rwa [show M - s - (M - t) = -(s - t) by ring, abs_neg] at h

private lemma arccos_inner_pos_of_ne_of_ne_neg {A B : S2} (hAB : A ≠ B) (hABn : A ≠ -B) :
    0 < Real.arccos ⟪A.1, B.1⟫ ∧ Real.arccos ⟪A.1, B.1⟫ < Real.pi :=
  have h := arccos_inner_mem_Ico_of_ne_neg hABn
  ⟨lt_of_le_of_ne h.1 (Ne.symm (mt (arccos_inner_eq_zero_iff A B).mp hAB)), h.2⟩

private lemma slerpCoeff_pos_of_ne_of_ne_neg {A B : S2} (hAB : A ≠ B) (hABn : A ≠ -B) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < slerpCoeff₀ (Real.arccos ⟪A.1, B.1⟫) t ∧ 0 < slerpCoeff₁ (Real.arccos ⟪A.1, B.1⟫) t := by
  obtain ⟨h0, hpi⟩ := arccos_inner_pos_of_ne_of_ne_neg hAB hABn
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  rw [slerpCoeff₀_eq_sin_div h0.ne', slerpCoeff₁_eq_sin_div h0.ne']
  exact ⟨div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr ht.2) h0)
    (by nlinarith [ht.1, hpi, h0])) hs,
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 h0) (by nlinarith [ht.2, hpi, h0])) hs⟩

private lemma sphericalDist_slerp_unitSpeed {A B : S2} (hAB : A ≠ B) (hABn : A ≠ -B) :
    let d := sphericalDist A B; ∀ s ∈ Icc 0 d, ∀ t ∈ Icc 0 d,
      sphericalDist (slerp A B (s / d)) (slerp A B (t / d)) ≤ |s - t| := by
  intro d s hs t ht; have hd_eq : d = Real.arccos ⟪A.1, B.1⟫ := sphericalDist_def A B
  obtain ⟨(hd_pos : 0 < d), (hd_pi : d < Real.pi)⟩ :=
    hd_eq ▸ arccos_inner_pos_of_ne_of_ne_neg hAB hABn
  have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hd_pos hd_pi
  have hcos_d : Real.cos d = ⟪A.1, B.1⟫ :=
    hd_eq ▸ Real.cos_arccos (inner_unitSphere_mem_Icc A B).1 (inner_unitSphere_mem_Icc A B).2
  have hcoe (u : ℝ) : (slerp A B (u / d) : E3) = Real.cos u • A.1 +
      (Real.sin u / Real.sin d) • (B.1 - Real.cos d • A.1) := by
    rw [coe_slerp_of_ne_of_ne_neg hAB hABn, ← hd_eq, show (1 - u / d) * d = d - u by field_simp,
      show u / d * d = u by field_simp, Real.sin_sub, show (Real.sin d * Real.cos u -
        Real.cos d * Real.sin u) / Real.sin d = Real.cos u - (Real.sin u / Real.sin d) *
        Real.cos d by field_simp, sub_smul, smul_sub, smul_smul]; abel
  have horth : ⟪A.1, B.1 - Real.cos d • A.1⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_s2, mul_one, hcos_d, sub_self]
  have hnorm_sq : ⟪B.1 - Real.cos d • A.1, B.1 - Real.cos d • A.1⟫ = Real.sin d ^ 2 := by
    have hBA : ⟪B.1, A.1⟫ = Real.cos d := by rw [real_inner_comm, hcos_d]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, inner_smul_right,
      real_inner_smul_left, inner_smul_right, inner_self_s2, inner_self_s2, hBA, ← hcos_d]
    nlinarith [Real.sin_sq_add_cos_sq d]
  have hinner : ⟪(slerp A B (s / d) : E3), (slerp A B (t / d) : E3)⟫ = Real.cos |s - t| := by
    have horth' : ⟪B.1 - Real.cos d • A.1, A.1⟫ = 0 := by rw [real_inner_comm, horth]
    rw [hcoe s, hcoe t, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_smul_left,
      inner_smul_right, real_inner_smul_left, inner_smul_right, inner_self_s2, horth, horth',
      hnorm_sq, Real.cos_abs, Real.cos_sub]; field_simp [hsin_pos.ne']; ring
  rw [sphericalDist_def, hinner, Real.arccos_cos (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hs.1, ht.2, hd_pi], by linarith [hs.2, ht.1, hd_pi]⟩)]

private lemma mem_slerp_Ioo_of_pos_comb {A B z : S2} (hAB : A ≠ B) (hABn : A ≠ -B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : z.1 = a • A.1 + b • B.1) :
    z ∈ slerp A B '' Ioo (0 : ℝ) 1 := by
  set α : ℝ := Real.arccos ⟪A.1, B.1⟫
  obtain ⟨(hα_pos : 0 < α), hα_pi⟩ := arccos_inner_pos_of_ne_of_ne_neg hAB hABn
  have hsinα := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_pi
  have hcosα : Real.cos α = ⟪A.1, B.1⟫ :=
    Real.cos_arccos (inner_unitSphere_mem_Icc A B).1 (inner_unitSphere_mem_Icc A B).2
  set θ : ℝ := Real.arccos ⟪A.1, z.1⟫
  have hθ_mem : θ ∈ Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosθ : Real.cos θ = a + b * Real.cos α := by
    rw [Real.cos_arccos (inner_unitSphere_mem_Icc A z).1 (inner_unitSphere_mem_Icc A z).2,
      hz, inner_add_right, inner_smul_right, inner_smul_right, inner_self_s2, mul_one, hcosα]
  have hnorm_z : a ^ 2 + 2 * a * b * Real.cos α + b ^ 2 = 1 := by
    have hBA : ⟪B.1, A.1⟫ = Real.cos α := by rw [real_inner_comm, hcosα]
    have h1 := inner_self_s2 z
    rw [hz, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      inner_smul_right, real_inner_smul_left, inner_smul_right, real_inner_smul_left,
      inner_smul_right, real_inner_smul_left, inner_smul_right, inner_self_s2, inner_self_s2,
      hBA, ← hcosα] at h1; linarith
  have hsinθ : Real.sin θ = b * Real.sin α := by
    have hsq : Real.sin θ ^ 2 = (b * Real.sin α) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq θ; rw [hcosθ] at h1
      linear_combination h1 - hnorm_z - b ^ 2 * Real.sin_sq_add_cos_sq α
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ_mem.1 hθ_mem.2, mul_pos hb hsinα]
  have hθ_pos : 0 < θ := lt_of_le_of_ne hθ_mem.1 fun h0 ↦ by
    rw [← h0, Real.sin_zero] at hsinθ; linarith [mul_pos hb hsinα]
  have hsin_sub : Real.sin (α - θ) = a * Real.sin α := by
    rw [Real.sin_sub, hcosθ, hsinθ]; nlinarith [Real.sin_sq_add_cos_sq α]
  have hθ_lt_α : θ < α := by
    by_contra hge; push Not at hge
    have hle0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ - α by linarith)
      (show θ - α ≤ Real.pi by linarith [hθ_mem.2, hα_pos])
    rw [show θ - α = -(α - θ) by ring, Real.sin_neg] at hle0; linarith [mul_pos ha hsinα]
  refine ⟨θ / α, ⟨div_pos hθ_pos hα_pos, (div_lt_one hα_pos).mpr hθ_lt_α⟩, Subtype.ext ?_⟩
  rw [coe_slerp_of_ne_of_ne_neg hAB hABn, show (1 - θ / α) * α = α - θ by field_simp,
    show θ / α * α = θ by field_simp, hsin_sub, hsinθ, mul_div_cancel_right₀ a hsinα.ne',
    mul_div_cancel_right₀ b hsinα.ne', ← hz]

private lemma tripleProd_swap_first (a b c : E3) :
    EuclideanSpace.tripleProd b a c = -EuclideanSpace.tripleProd a b c := by
  rw [EuclideanSpace.tripleProd_cyclic b a c, EuclideanSpace.tripleProd_swap_last]
private lemma inner_sphericalTriangleNormal_self (a b c : E3) :
    ⟪a, sphericalTriangleNormal a b c⟫ = (EuclideanSpace.tripleProd a b c) ^ 2 := by
  rw [sphericalTriangleNormal_def, inner_smul_right, EuclideanSpace.tripleProd_def,
    EuclideanSpace.cross_def, sq]
private lemma inner_sphericalTriangleNormal_left (a b c : E3) :
    ⟪b, sphericalTriangleNormal a b c⟫ = 0 := by
  rw [sphericalTriangleNormal_def, inner_smul_right, ← EuclideanSpace.cross_def,
    EuclideanSpace.inner_self_cross, mul_zero]
private lemma inner_sphericalTriangleNormal_right (a b c : E3) :
    ⟪c, sphericalTriangleNormal a b c⟫ = 0 := by
  rw [sphericalTriangleNormal_def, inner_smul_right, ← EuclideanSpace.cross_def,
    EuclideanSpace.inner_cross_self, mul_zero]
private noncomputable def basisFin3 {v : Fin 3 → E3} (hli : LinearIndependent ℝ v) :
    Module.Basis (Fin 3) ℝ E3 := Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq
  ((finrank_span_eq_card hli).trans ((Fintype.card_fin 3).trans
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))).ge
private lemma tripleProd_sq_smul_eq {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) (x : E3) :
    (EuclideanSpace.tripleProd a b c) ^ 2 • x = ⟪x, sphericalTriangleNormal a b c⟫ • a +
      ⟪x, sphericalTriangleNormal b a c⟫ • b + ⟪x, sphericalTriangleNormal c a b⟫ • c := by
  have hx_eq : x = (basisFin3 hli).repr x 0 • a + (basisFin3 hli).repr x 1 • b +
      (basisFin3 hli).repr x 2 • c := by
    simpa [Fin.sum_univ_three, basisFin3] using ((basisFin3 hli).sum_repr x).symm
  rw [hx_eq]; simp only [inner_add_left, real_inner_smul_left, inner_sphericalTriangleNormal_self,
    inner_sphericalTriangleNormal_left, inner_sphericalTriangleNormal_right,
    tripleProd_swap_first a b c, EuclideanSpace.tripleProd_cyclic c a b]; module
private lemma tripleProd_sq_pos {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) :
    0 < (EuclideanSpace.tripleProd a b c) ^ 2 :=
  sq_pos_of_ne_zero (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli)
private lemma sphericalTriangleNormal_ne_zero {a b c : E3} (hli : LinearIndependent ℝ ![a, b, c]) :
    sphericalTriangleNormal c a b ≠ 0 := fun h0 ↦ by
  have h1 := inner_sphericalTriangleNormal_self c a b
  rw [h0, inner_zero_right, EuclideanSpace.tripleProd_cyclic c a b] at h1
  exact (tripleProd_sq_pos hli).ne' h1.symm
private lemma smul_inv_decomp {Δ : ℝ} (hΔ : 0 < Δ) {y u v : E3} {a b : ℝ}
    (h : Δ • y = a • u + b • v) : y = (a / Δ) • u + (b / Δ) • v := by
  simpa [smul_smul, inv_mul_cancel₀ hΔ.ne', smul_add, div_eq_inv_mul] using
    congrArg (fun w : E3 ↦ Δ⁻¹ • w) h

private lemma ne_and_ne_neg_of_li3_s2 {A B C : S2} (hli : LinearIndependent ℝ ![A.1, B.1, C.1]) :
    (A ≠ B ∧ A ≠ -B) ∧ (B ≠ C ∧ B ≠ -C) ∧ (C ≠ A ∧ C ≠ -A) := by
  have hpair (i j : Fin 3) (hij : i ≠ j) : (![A.1, B.1, C.1] i ≠ ![A.1, B.1, C.1] j) ∧
      (![A.1, B.1, C.1] i ≠ -(![A.1, B.1, C.1] j)) :=
    ⟨fun heq ↦ hij (hli.injective heq), fun hneg ↦ by
      have hcomb := Fintype.linearIndependent_iff.mp hli
        (fun k ↦ if k = i then (1 : ℝ) else if k = j then 1 else 0)
      simpa using hcomb (by rw [Finset.sum_eq_add i j hij (fun k _ hki ↦ by simp [hki.1, hki.2])
        (by simp) (by simp)]; simp [hij.symm, hneg]) i⟩
  have h01 := hpair 0 1 (by decide); have h12 := hpair 1 2 (by decide)
  have h20 := hpair 2 0 (by decide)
  exact ⟨⟨fun h ↦ h01.1 (congrArg Subtype.val h), fun h ↦ h01.2 (congrArg Subtype.val h)⟩,
    ⟨fun h ↦ h12.1 (congrArg Subtype.val h), fun h ↦ h12.2 (congrArg Subtype.val h)⟩,
    ⟨fun h ↦ h20.1 (congrArg Subtype.val h), fun h ↦ h20.2 (congrArg Subtype.val h)⟩⟩

private lemma onb_decomp_fin3 {R e₁ e₂ : E3} (hR : ‖R‖ = 1) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (h01 : ⟪R, e₁⟫ = 0) (h02 : ⟪R, e₂⟫ = 0) (h12 : ⟪e₁, e₂⟫ = 0) (v : E3) :
    v = ⟪R, v⟫ • R + ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ := by
  have h10 : ⟪e₁, R⟫ = 0 := real_inner_comm R e₁ ▸ h01
  have h20 : ⟪e₂, R⟫ = 0 := real_inner_comm R e₂ ▸ h02
  have h21 : ⟪e₂, e₁⟫ = 0 := real_inner_comm e₁ e₂ ▸ h12
  have horth : Orthonormal ℝ ![R, e₁, e₂] := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hR, he₁, he₂, h01, h02, h12, h10, h20, h21]
  let B := basisFin3 horth.linearIndependent
  have hv : v = B.repr v 0 • R + B.repr v 1 • e₁ + B.repr v 2 • e₂ := by
    simpa [Fin.sum_univ_three, B, basisFin3] using (B.sum_repr v).symm
  have hc (w : E3) : ⟪w, v⟫ = ⟪w, B.repr v 0 • R + B.repr v 1 • e₁ + B.repr v 2 • e₂⟫ :=
    congrArg (⟪w, ·⟫) hv
  rw [show ⟪R, v⟫ = B.repr v 0 by
      simpa [inner_add_right, inner_smul_right, hR, h01, h02] using hc R,
    show ⟪e₁, v⟫ = B.repr v 1 by
      simpa [inner_add_right, inner_smul_right, he₁, h10, h12] using hc e₁,
    show ⟪e₂, v⟫ = B.repr v 2 by
      simpa [inner_add_right, inner_smul_right, he₂, h20, h21] using hc e₂]
  exact hv

private lemma inner_pos_of_comb_two_left {Δ a b : ℝ} (hΔ : 0 < Δ) (ha : 0 < a)
    {x u v n : E3} (hx : Δ • x = a • u + b • v) (hu : 0 < ⟪u, n⟫) (hv : ⟪v, n⟫ = 0) :
    0 < ⟪x, n⟫ := by
  have h1 := congrArg (⟪·, n⟫) hx; rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, hv, mul_zero, add_zero] at h1; nlinarith

/-! ### Part 2: Hinge-Perturbation Rigidity for Symmetric Extremals -/

private lemma linearIndependent_chord_and_hemisphere {P Q R : S2} {n_G : E3}
    (hPnG : ⟪P.1, n_G⟫ = 0) (hQnG : ⟪Q.1, n_G⟫ = 0) (hRnG : 0 < ⟪R.1, n_G⟫)
    (hPQ : P ≠ Q) (hPQn : P ≠ -Q) : LinearIndependent ℝ ![P.1, Q.1, R.1] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have hg2 : g 2 = 0 := by have h0 := congrArg (⟪·, n_G⟫) hg; rw [inner_add_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hPnG, hQnG,
    inner_zero_left] at h0; nlinarith
  rw [hg2, zero_smul, add_zero] at hg
  have hPQ_li : LinearIndependent ℝ ![P.1, Q.1] := by
    rw [← EuclideanSpace.cross_ne_zero_iff_linearIndependent]; intro h0
    have hsq := EuclideanSpace.norm_sq_cross P.1 Q.1
    rw [h0, norm_zero, zero_pow two_ne_zero, norm_coe_s2, norm_coe_s2, one_pow, mul_one] at hsq
    have := lt_of_le_of_ne (inner_unitSphere_mem_Icc P Q).2
      (mt (inner_unitSphere_eq_one_iff P Q).mp hPQ)
    have := lt_of_le_of_ne (inner_unitSphere_mem_Icc P Q).1
      (Ne.symm (mt (inner_unitSphere_eq_neg_one_iff P Q).mp hPQn)); nlinarith
  have hg01 := Fintype.linearIndependent_iff.mp hPQ_li ![g 0, g 1]
    (by simpa [Fin.sum_univ_two] using hg)
  intro i; fin_cases i <;> [exact hg01 0; exact hg01 1; exact hg2]

private lemma s2_eq_of_pos_smul_eq {x y : S2} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : a • x.1 = b • y.1) : x = y := by
  have hnorm := congrArg norm h; rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb, norm_coe_s2, norm_coe_s2, mul_one, mul_one] at hnorm
  exact Subtype.ext (smul_right_injective E3 ha.ne' (by rwa [← hnorm] at h))

private lemma mem_closure_of_pos_comb_three {D : Set S2}
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    {P Q R x : S2} (hP : P ∈ closure D) (hQ : Q ∈ closure D) (hR : R ∈ closure D)
    {c a b d : ℝ} (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hx : c • x.1 = a • P.1 + b • Q.1 + d • R.1) : x ∈ closure D := by
  let C : Set E3 := {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ u ∈ closure D, w = r • (u : E3)}
  have hadd : ∀ {u v : E3}, u ∈ C → v ∈ C → u + v ∈ C := fun hu hv ↦ by
    obtain ⟨r, hr, y, hy, hEq⟩ := hconv hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    exact ⟨2 * r, by linarith, y, hy,
      by rw [mul_smul, ← hEq, smul_add, smul_smul, smul_smul]; norm_num⟩
  obtain ⟨r, hr, y, hy, hEq⟩ :=
    hx ▸ hadd (hadd ⟨a, ha, P, hP, rfl⟩ ⟨b, hb, Q, hQ, rfl⟩) ⟨d, hd, R, hR, rfl⟩
  exact (s2_eq_of_pos_smul_eq hc hr hEq) ▸ hy

private lemma chord_of_ear_nonempty {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    (hDint : D = interior (closure D)) {n_G : E3} {P Q R : S2}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) (hP_fr : P ∈ frontier D) (hR_fr : R ∈ frontier D)
    (hPnG : ⟪P.1, n_G⟫ = 0) (hRnG : 0 < ⟪R.1, n_G⟫) (hT_sub : sphericalTriangle P Q R ⊆ D)
    (hear : (D ∩ Metric.openHemisphere n_G ∩
      {x : S2 | ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ ≤ 0}).Nonempty) :
    frontier D ∩ {x : S2 | ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ = 0} = {P, R} ∧
    slerp P R '' Ioo (0 : ℝ) 1 ⊆ D ∩ Metric.openHemisphere n_G ∩
      {x : S2 | ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ ≤ 0} := by
  set nRP : E3 := sphericalTriangleNormal Q.1 P.1 R.1
  have hΔ_ne := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli
  have hnRP_ne : nRP ≠ 0 := fun h0 ↦ by
    have h1 := inner_sphericalTriangleNormal_self Q.1 P.1 R.1
    rw [show sphericalTriangleNormal Q.1 P.1 R.1 = nRP from rfl, h0, inner_zero_right,
      tripleProd_swap_first P.1 Q.1 R.1, neg_sq] at h1; exact hΔ_ne (sq_eq_zero_iff.mp h1.symm)
  obtain ⟨x₀, ⟨hx₀D, _⟩, hx₀le⟩ := hear
  obtain ⟨w, hwD, hwnRP⟩ : ∃ w ∈ D, ⟪w.1, nRP⟫ = 0 := by
    rcases eq_or_lt_of_le (show ⟪x₀.1, nRP⟫ ≤ 0 from hx₀le) with h0 | hlt; · exact ⟨x₀, hx₀D, h0⟩
    obtain ⟨z₀, hz₀T⟩ := sphericalTriangle_nonempty hli
    have hz₀_pos : 0 < ⟪z₀.1, nRP⟫ := by
      have h := (mem_sphericalTriangle_iff.mp hz₀T).2.1; rwa [sphericalTriangleNormal_swap] at h
    have hx₀z₀_ne : x₀ ≠ -z₀ := ne_neg_of_inner_pos
      (mem_openHemisphere.mp (hcl (subset_closure hx₀D)))
      (mem_openHemisphere.mp (hcl (subset_closure (hT_sub hz₀T))))
    have hf_cont : Continuous (fun t ↦ ⟪(slerp x₀ z₀ t).1, nRP⟫) :=
      (continuous_iff_continuousAt.mpr fun t ↦ (continuousAt_coe_slerp hx₀z₀_ne t).comp_of_eq
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt rfl).inner
        continuous_const
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
      ⟨by simpa [slerp_zero] using hlt.le, by simpa [slerp_one hx₀z₀_ne] using hz₀_pos.le⟩
    exact ⟨slerp x₀ z₀ t, slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint
      hx₀D (subset_closure (hT_sub hz₀T)) ht.1 (lt_of_le_of_ne ht.2 fun h1 ↦ by
        dsimp only at hft; rw [h1, slerp_one hx₀z₀_ne] at hft; linarith), hft⟩
  obtain ⟨A, B, _, _, _, _, _, hABn, _, hD_eq, hfr_eq⟩ :=
    convex_chord_inter_greatCircle hopen hcl hconv hDint hnRP_ne hwD hwnRP
  have hP_in : P ∈ ({A, B} : Set S2) := hfr_eq ▸ ⟨hP_fr, inner_sphericalTriangleNormal_left _ _ _⟩
  have hR_in : R ∈ ({A, B} : Set S2) := hfr_eq ▸ ⟨hR_fr, inner_sphericalTriangleNormal_right _ _ _⟩
  have hPR_ne : P ≠ R := fun h ↦ by rw [h] at hPnG; linarith
  have ⟨hpair, hslerp_eq⟩ : ({A, B} : Set S2) = {P, R} ∧
      slerp P R '' Ioo (0 : ℝ) 1 = slerp A B '' Ioo (0 : ℝ) 1 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hP_in hR_in
    rcases hP_in with rfl | rfl <;> rcases hR_in with rfl | rfl
    exacts [absurd rfl hPR_ne, ⟨rfl, rfl⟩, ⟨pair_comm _ _, by
      ext z; exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        (slerp_symm hABn t).trans h⟩, fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2],
        by linarith [ht.1]⟩, ((slerp_symm hABn (1 - t)).symm.trans (by ring_nf)).trans h⟩⟩⟩,
      absurd rfl hPR_ne]
  refine ⟨hfr_eq.trans hpair, ?_⟩; rintro x ⟨t, ht, rfl⟩
  have hxD_eq : slerp P R t ∈ D ∩ {z : S2 | ⟪z.1, nRP⟫ = 0} := hD_eq ▸ hslerp_eq ▸ ⟨t, ht, rfl⟩
  have hPR_neg : P ≠ -R := ne_neg_of_inner_pos
    (mem_openHemisphere.mp (hcl hP_fr.1)) (mem_openHemisphere.mp (hcl hR_fr.1))
  refine ⟨⟨hxD_eq.1, mem_openHemisphere.mpr ?_⟩, le_of_eq hxD_eq.2⟩
  rw [coe_slerp_of_ne_neg hPR_neg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    hPnG, mul_zero, zero_add]
  exact mul_pos (slerpCoeff_pos_of_ne_of_ne_neg hPR_ne hPR_neg ht).2 hRnG

private lemma hinge_upper_half_props {D : Set S2} (hopen : IsOpen D) {n_G n_H : E3} {P Q R : S2}
    (hli : LinearIndependent ℝ ![P.1, Q.1, R.1]) (hPnG : ⟪P.1, n_G⟫ = 0) (hQnG : ⟪Q.1, n_G⟫ = 0)
    (hRnG : 0 < ⟪R.1, n_G⟫) (hvP_D : ∀ x ∈ D, 0 < ⟪x.1, Q.1 - ⟪P.1, Q.1⟫ • P.1⟫)
    (hvQ_D : ∀ x ∈ D, 0 < ⟪x.1, P.1 - ⟪Q.1, P.1⟫ • Q.1⟫) (hnH_R : ⟪R.1, n_H⟫ = 0)
    (hnH_D : ∀ x ∈ D, 0 < ⟪x.1, n_H⟫) (hnH_P : 0 ≤ ⟪P.1, n_H⟫) (hnH_Q : 0 ≤ ⟪Q.1, n_H⟫)
    (hT_sub_D : sphericalTriangle P Q R ⊆ D) {g : E3 ≃ₗᵢ[ℝ] E3} (hgR : g.sphereEquiv 1 R = R)
    (hli' : LinearIndependent ℝ ![P.1, (g.sphereEquiv 1 Q).1, R.1]) {cRP cRQ : ℝ}
    (hcRP_pos : 0 < cRP) (hcRP_eq : sphericalTriangleNormal Q.1 P.1 R.1 =
      cRP • sphericalTriangleNormal (g.sphereEquiv 1 Q).1 P.1 R.1)
    (hcRQ_pos : 0 < cRQ) (hcRQ_eq : g (sphericalTriangleNormal P.1 Q.1 R.1) =
      cRQ • sphericalTriangleNormal P.1 (g.sphereEquiv 1 Q).1 R.1)
    (hPR_open : ∀ x : S2, 0 < ⟪x.1, Q.1 - ⟪P.1, Q.1⟫ • P.1⟫ →
      ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ < 0 →
      0 < ⟪x.1, sphericalTriangleNormal R.1 P.1 (g.sphereEquiv 1 Q).1⟫)
    (hRQ_open : ∀ x : S2, 0 < ⟪x.1, P.1 - ⟪Q.1, P.1⟫ • Q.1⟫ →
      ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0 →
      0 < ⟪(g.sphereEquiv 1 x).1, sphericalTriangleNormal R.1 P.1 (g.sphereEquiv 1 Q).1⟫)
    (hsep : ∀ x : S2, 0 < ⟪x.1, n_H⟫ → ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0 →
      0 < ⟪(g.sphereEquiv 1 x).1, sphericalTriangleNormal Q.1 P.1 R.1⟫) :
    let Q' : S2 := g.sphereEquiv 1 Q; let D₁ : Set S2 := D ∩ Metric.openHemisphere n_G
    let E_PR : Set S2 := D₁ ∩ {x : S2 | ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ ≤ 0}
    let E_RQ : Set S2 := D₁ ∩ {x : S2 | ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ ≤ 0}
    let T : Set S2 := sphericalTriangle P Q R; let T' : Set S2 := sphericalTriangle P Q' R
    let D₁' : Set S2 := E_PR ∪ T' ∪ (g.sphereEquiv 1 '' E_RQ)
    D₁ = E_PR ∪ T ∪ E_RQ ∧ Disjoint E_PR E_RQ ∧ Disjoint E_PR T ∧ Disjoint E_RQ T ∧
    IsOpen D₁' ∧ D₁' ⊆ Metric.openHemisphere (sphericalTriangleNormal R.1 P.1 Q'.1) ∧
    Disjoint E_PR (g.sphereEquiv 1 '' E_RQ) ∧ Disjoint E_PR T' ∧
    Disjoint (g.sphereEquiv 1 '' E_RQ) T' := by
  intro Q' D₁ E_PR E_RQ T T' D₁'
  set nRP := sphericalTriangleNormal Q.1 P.1 R.1; set nRQ := sphericalTriangleNormal P.1 Q.1 R.1
  set nPQ := sphericalTriangleNormal R.1 P.1 Q.1; set n' := sphericalTriangleNormal R.1 P.1 Q'.1
  set nRP' := sphericalTriangleNormal Q'.1 P.1 R.1; set nRQ' := sphericalTriangleNormal P.1 Q'.1 R.1
  have hΔ_pos := tripleProd_sq_pos hli; have hΔ'_pos := tripleProd_sq_pos hli'
  have hinner_nG (x : E3) : (EuclideanSpace.tripleProd P.1 Q.1 R.1) ^ 2 * ⟪x, n_G⟫ =
      ⟪x, nPQ⟫ * ⟪R.1, n_G⟫ := by
    simpa [real_inner_smul_left, inner_add_left, hPnG, hQnG] using
      congrArg (⟪·, n_G⟫) (tripleProd_sq_smul_eq hli x)
  have hinner_nH (x : E3) : (EuclideanSpace.tripleProd P.1 Q.1 R.1) ^ 2 * ⟪x, n_H⟫ =
      ⟪x, nRQ⟫ * ⟪P.1, n_H⟫ + ⟪x, nRP⟫ * ⟪Q.1, n_H⟫ := by
    simpa [real_inner_smul_left, inner_add_left, hnH_R] using
      congrArg (⟪·, n_H⟫) (tripleProd_sq_smul_eq hli x)
  have hD₁_eq : D₁ = E_PR ∪ T ∪ E_RQ := by
    ext x; refine ⟨fun hx ↦ ?_, by rintro ((hx | hx) | hx); exacts [hx.1, ⟨hT_sub_D hx,
      mem_openHemisphere.mpr
        (by have := hinner_nG x.1; nlinarith [(mem_sphericalTriangle_iff.mp hx).2.2])⟩, hx.1]⟩
    by_cases h1 : ⟪x.1, nRP⟫ ≤ 0; · exact Or.inl (Or.inl ⟨hx, h1⟩)
    by_cases h2 : ⟪x.1, nRQ⟫ ≤ 0; · exact Or.inr ⟨hx, h2⟩
    push Not at h1 h2; have := hinner_nG x.1; have := mem_openHemisphere.mp hx.2
    exact Or.inl (Or.inr (mem_sphericalTriangle_iff.mpr
      ⟨h2, by rwa [sphericalTriangleNormal_swap], by nlinarith⟩))
  have hdisj_PR_RQ : Disjoint E_PR E_RQ := disjoint_left.mpr fun x h1 h2 ↦ by
    have := hnH_D x h1.1.1; have := hinner_nH x.1
    have h1le : ⟪x.1, nRP⟫ ≤ 0 := h1.2; have h2le : ⟪x.1, nRQ⟫ ≤ 0 := h2.2; nlinarith
  have hdisj_PR_T : Disjoint E_PR T := disjoint_left.mpr fun x h1 h2 ↦ by
    have h := (mem_sphericalTriangle_iff.mp h2).2.1; rw [sphericalTriangleNormal_swap] at h
    linarith [show ⟪x.1, nRP⟫ ≤ 0 from h1.2]
  have hdisj_RQ_T : Disjoint E_RQ T := disjoint_left.mpr
    fun x h1 h2 ↦ by linarith [(mem_sphericalTriangle_iff.mp h2).1, show ⟪x.1, nRQ⟫ ≤ 0 from h1.2]
  have hE_PR_zero (x : S2) (hx : x ∈ E_PR) (h0 : ⟪x.1, nRP⟫ = 0) :
      0 < ⟪x.1, nRQ'⟫ ∧ 0 < ⟪x.1, n'⟫ := by
    have := hinner_nH x.1; have := hnH_D x hx.1.1; have := hinner_nG x.1
    have := mem_openHemisphere.mp hx.1.2; have hexp := tripleProd_sq_smul_eq hli x.1
    rw [show sphericalTriangleNormal Q.1 P.1 R.1 = nRP from rfl, h0, zero_smul, add_zero] at hexp
    exact ⟨inner_pos_of_comb_two_left hΔ_pos (by nlinarith) hexp
        (by rw [inner_sphericalTriangleNormal_self]; exact hΔ'_pos)
        (inner_sphericalTriangleNormal_right _ _ _),
      inner_pos_of_comb_two_left hΔ_pos (by nlinarith) (hexp.trans (add_comm _ _)) (by
        rw [inner_sphericalTriangleNormal_self, EuclideanSpace.tripleProd_cyclic]; exact hΔ'_pos)
        (inner_sphericalTriangleNormal_left _ _ _)⟩
  have hE_RQ_zero (x : S2) (hx : x ∈ E_RQ) (h0 : ⟪x.1, nRQ⟫ = 0) :
      0 < ⟪(g.sphereEquiv 1 x).1, nRP'⟫ ∧ 0 < ⟪(g.sphereEquiv 1 x).1, n'⟫ := by
    have := hinner_nH x.1; have := hnH_D x hx.1.1; have := hinner_nG x.1
    have := mem_openHemisphere.mp hx.1.2
    have hgR' : g R.1 = R.1 := by
      simpa only [LinearIsometryEquiv.coe_sphereEquiv_apply] using congrArg Subtype.val hgR
    have hexp := congrArg g (tripleProd_sq_smul_eq hli x.1)
    rw [show sphericalTriangleNormal P.1 Q.1 R.1 = nRQ from rfl, h0, zero_smul, zero_add,
      map_smul, map_add, map_smul, map_smul, hgR',
      ← LinearIsometryEquiv.coe_sphereEquiv_apply g 1 x,
      ← LinearIsometryEquiv.coe_sphereEquiv_apply g 1 Q,
      show (g.sphereEquiv 1 Q).1 = Q'.1 from rfl] at hexp
    exact ⟨inner_pos_of_comb_two_left hΔ_pos (by nlinarith) hexp (by
        rw [inner_sphericalTriangleNormal_self, tripleProd_swap_first, neg_sq]; exact hΔ'_pos)
        (inner_sphericalTriangleNormal_right _ _ _),
      inner_pos_of_comb_two_left hΔ_pos (by nlinarith) (hexp.trans (add_comm _ _)) (by
        rw [inner_sphericalTriangleNormal_self, EuclideanSpace.tripleProd_cyclic]; exact hΔ'_pos)
        (inner_sphericalTriangleNormal_right _ _ _)⟩
  have hD₁'_hemi : D₁' ⊆ Metric.openHemisphere n' := by
    rintro y ((hy | hy) | ⟨x, hx, rfl⟩)
    · rw [mem_openHemisphere]; rcases eq_or_lt_of_le (show ⟪y.1, nRP⟫ ≤ 0 from hy.2) with h0 | hlt
      exacts [(hE_PR_zero y hy h0).2, hPR_open y (hvP_D y hy.1.1) hlt]
    · exact mem_openHemisphere.mpr (mem_sphericalTriangle_iff.mp hy).2.2
    · rw [mem_openHemisphere]; rcases eq_or_lt_of_le (show ⟪x.1, nRQ⟫ ≤ 0 from hx.2) with h0 | hlt
      exacts [(hE_RQ_zero x hx h0).2, hRQ_open x (hvQ_D x hx.1.1) hlt]
  have hdisj_PR_gRQ : Disjoint E_PR (g.sphereEquiv 1 '' E_RQ) :=
    disjoint_left.mpr fun y h1 ⟨x, hx, hy⟩ ↦ by
      subst hy; have h1le : ⟪(g.sphereEquiv 1 x).1, nRP⟫ ≤ 0 := h1.2
      rcases eq_or_lt_of_le (show ⟪x.1, nRQ⟫ ≤ 0 from hx.2) with h0 | hlt
      · have hp := (hE_RQ_zero x hx h0).1; rw [hcRP_eq, inner_smul_right] at h1le; nlinarith
      · linarith [hsep x (hnH_D x hx.1.1) hlt]
  have hdisj_PR_T' : Disjoint E_PR T' := disjoint_left.mpr fun y h1 h2 ↦ by
    have h := (mem_sphericalTriangle_iff.mp h2).2.1; rw [sphericalTriangleNormal_swap] at h
    have h1le : ⟪y.1, nRP⟫ ≤ 0 := h1.2; rw [hcRP_eq, inner_smul_right] at h1le; nlinarith
  have hdisj_gRQ_T' : Disjoint (g.sphereEquiv 1 '' E_RQ) T' :=
    disjoint_left.mpr fun y ⟨x, hx, hy⟩ h2 ↦ by
      subst hy; have h := (mem_sphericalTriangle_iff.mp h2).1
      have hle : ⟪(g.sphereEquiv 1 x).1, g nRQ⟫ ≤ 0 := by
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.inner_map_map]
        exact hx.2
      rw [hcRQ_eq, inner_smul_right] at hle; nlinarith
  have hD₁_open : IsOpen D₁ := hopen.inter (isOpen_openHemisphere _)
  have hisOpen_lt (v : E3) : IsOpen {z : S2 | ⟪z.1, v⟫ < 0} :=
    isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const
  have hD₁'_open : IsOpen D₁' := by
    rw [isOpen_iff_forall_mem_open]; rintro y ((hy | hy) | ⟨x, hx, rfl⟩)
    · rcases eq_or_lt_of_le (show ⟪y.1, nRP⟫ ≤ 0 from hy.2) with h0 | hlt
      · obtain ⟨hRQ', hn'⟩ := hE_PR_zero y hy h0
        refine ⟨D₁ ∩ Metric.openHemisphere n' ∩ Metric.openHemisphere nRQ', fun z hz ↦ ?_,
          (hD₁_open.inter (isOpen_openHemisphere _)).inter (isOpen_openHemisphere _),
          ⟨⟨hy.1, mem_openHemisphere.mpr hn'⟩, mem_openHemisphere.mpr hRQ'⟩⟩
        by_cases hz_le : ⟪z.1, nRP⟫ ≤ 0; · exact Or.inl (Or.inl ⟨hz.1.1, hz_le⟩)
        push Not at hz_le; rw [hcRP_eq, inner_smul_right] at hz_le
        exact Or.inl (Or.inr (mem_sphericalTriangle_iff.mpr ⟨mem_openHemisphere.mp hz.2,
          by rw [sphericalTriangleNormal_swap]; nlinarith, mem_openHemisphere.mp hz.1.2⟩))
      · exact ⟨D₁ ∩ {z : S2 | ⟪z.1, nRP⟫ < 0},
          fun z hz ↦ Or.inl (Or.inl ⟨hz.1, le_of_lt (show ⟪z.1, nRP⟫ < 0 from hz.2)⟩),
          hD₁_open.inter (hisOpen_lt _), ⟨hy.1, hlt⟩⟩
    · exact ⟨T', fun z hz ↦ Or.inl (Or.inr hz), isOpen_sphericalTriangle P Q' R, hy⟩
    · rcases eq_or_lt_of_le (show ⟪x.1, nRQ⟫ ≤ 0 from hx.2) with h0 | hlt
      · obtain ⟨hRP', hn'⟩ := hE_RQ_zero x hx h0
        refine ⟨(g.sphereEquiv 1 '' D₁) ∩ Metric.openHemisphere n' ∩ Metric.openHemisphere nRP',
          fun z hz ↦ ?_, ((isOpen_image_sphereEquiv g hD₁_open).inter
            (isOpen_openHemisphere _)).inter (isOpen_openHemisphere _),
          ⟨⟨mem_image_of_mem _ hx.1, mem_openHemisphere.mpr hn'⟩, mem_openHemisphere.mpr hRP'⟩⟩
        obtain ⟨w, hw, rfl⟩ := hz.1.1
        by_cases hw_le : ⟪w.1, nRQ⟫ ≤ 0; · exact Or.inr ⟨w, ⟨hw, hw_le⟩, rfl⟩
        push Not at hw_le; rw [← LinearIsometryEquiv.inner_map_map g w.1 nRQ,
          ← LinearIsometryEquiv.coe_sphereEquiv_apply g 1 w, hcRQ_eq, inner_smul_right] at hw_le
        exact Or.inl (Or.inr (mem_sphericalTriangle_iff.mpr ⟨by nlinarith,
          by rw [sphericalTriangleNormal_swap]; exact mem_openHemisphere.mp hz.2,
          mem_openHemisphere.mp hz.1.2⟩))
      · exact ⟨g.sphereEquiv 1 '' (D₁ ∩ {z : S2 | ⟪z.1, nRQ⟫ < 0}),
          fun z ⟨w, hw, hwz⟩ ↦ Or.inr ⟨w, ⟨hw.1, le_of_lt (show ⟪w.1, nRQ⟫ < 0 from hw.2)⟩, hwz⟩,
          isOpen_image_sphereEquiv g (hD₁_open.inter (hisOpen_lt _)), ⟨x, ⟨hx.1, hlt⟩, rfl⟩⟩
  exact ⟨hD₁_eq, hdisj_PR_RQ, hdisj_PR_T, hdisj_RQ_T, hD₁'_open, hD₁'_hemi,
    hdisj_PR_gRQ, hdisj_PR_T', hdisj_gRQ_T'⟩

private noncomputable abbrev reflOn (n : E3) : S2 ≃ S2 :=
  (Submodule.reflection (ℝ ∙ (‖n‖⁻¹ • n))ᗮ).sphereEquiv 1

private lemma refl_norm_inv_inner {n : E3} (hn : n ≠ 0) (x : S2) :
    ⟪((Submodule.reflection (ℝ ∙ (‖n‖⁻¹ • n))ᗮ).sphereEquiv 1 x).1, n⟫ = -⟪x.1, n⟫ := by
  set u : E3 := ‖n‖⁻¹ • n
  have hu : ‖u‖ = 1 := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg n)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  have hn_eq : n = ‖n‖ • u := by rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
  conv_lhs => rw [hn_eq, inner_smul_right, inner_refl_self_left hu]
  rw [mul_neg, ← inner_smul_right, ← hn_eq]

private lemma refl_norm_inv_fix {n : E3} (x : S2) (hx : ⟪x.1, n⟫ = 0) :
    (Submodule.reflection (ℝ ∙ (‖n‖⁻¹ • n))ᗮ).sphereEquiv 1 x = x := Subtype.ext (by
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
  exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; simp [inner_smul_right, hx]))

private lemma hinge_doubled_open_and_area {P Q' R : S2}
    (hli' : LinearIndependent ℝ ![P.1, Q'.1, R.1]) {D₁' : Set S2} (hD₁'_open : IsOpen D₁')
    (hD₁'_hemi : D₁' ⊆ Metric.openHemisphere (sphericalTriangleNormal R.1 P.1 Q'.1))
    (hT'_sub : sphericalTriangle P Q' R ⊆ D₁') :
    let n' : E3 := sphericalTriangleNormal R.1 P.1 Q'.1
    let τ' := (Submodule.reflection (ℝ ∙ (‖n'‖⁻¹ • n'))ᗮ).sphereEquiv 1
    let D' : Set S2 := D₁' ∪ (slerp P Q' '' Ioo (0 : ℝ) 1) ∪ (τ' '' D₁')
    IsOpen D' ∧ τ' '' D' = D' ∧ (σ D').toReal = 2 * (σ D₁').toReal := by
  intro n' τ' D'; obtain ⟨⟨hPQ'_ne, hPQ'_neg⟩, _, _⟩ := ne_and_ne_neg_of_li3_s2 hli'
  set nRP' := sphericalTriangleNormal Q'.1 P.1 R.1; set nRQ' := sphericalTriangleNormal P.1 Q'.1 R.1
  have hΔ'_pos := tripleProd_sq_pos hli'
  have hn'_ne : n' ≠ 0 := sphericalTriangleNormal_ne_zero hli'
  have hτ'_inv : ∀ x : S2, τ' (τ' x) = x := refl_sphereEquiv_involutive (‖n'‖⁻¹ • n')
  have hτ'_inner : ∀ x : S2, ⟪(τ' x).1, n'⟫ = -⟪x.1, n'⟫ := refl_norm_inv_inner hn'_ne
  have hsl_n' (lam : ℝ) : ⟪(slerp P Q' lam).1, n'⟫ = 0 := by
    rw [coe_slerp_of_ne_neg hPQ'_neg, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_sphericalTriangleNormal_left, inner_sphericalTriangleNormal_right]; ring
  have hτ'_D' : τ' '' D' = D' := by
    have hmem : ∀ x ∈ D', τ' x ∈ D' := by
      rintro x ((h | ⟨lam, hlam, rfl⟩) | ⟨y, hy, rfl⟩)
      exacts [Or.inr ⟨x, h, rfl⟩, Or.inl (Or.inr ⟨lam, hlam,
        (refl_norm_inv_fix _ (hsl_n' lam)).symm⟩), by rw [hτ'_inv]; exact Or.inl (Or.inl hy)]
    ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hmem y hy, fun hx ↦ ⟨τ' x, hmem x hx, hτ'_inv x⟩⟩
  have hD'_open : IsOpen D' := by
    rw [isOpen_iff_forall_mem_open]; rintro y ((hy | ⟨lam, hlam, rfl⟩) | hy)
    · exact ⟨D₁', fun z hz ↦ Or.inl (Or.inl hz), hD₁'_open, hy⟩
    · let U : Set S2 := Metric.openHemisphere nRQ' ∩ Metric.openHemisphere nRP'
      have hU_open : IsOpen U := (isOpen_openHemisphere _).inter (isOpen_openHemisphere _)
      have hV_open : IsOpen (U ∩ τ' ⁻¹' U) := hU_open.inter (hU_open.preimage (by
        rw [sphereEquiv_eq_homeo]
        exact ((Submodule.reflection (ℝ ∙ (‖n'‖⁻¹ • n'))ᗮ).sphereHomeomorph 1).continuous))
      obtain ⟨hc0, hc1⟩ := slerpCoeff_pos_of_ne_of_ne_neg hPQ'_ne hPQ'_neg hlam
      have hyU : slerp P Q' lam ∈ U := ⟨mem_openHemisphere.mpr (by
        rw [coe_slerp_of_ne_neg hPQ'_neg, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_sphericalTriangleNormal_self,
          inner_sphericalTriangleNormal_left, mul_zero, add_zero]; exact mul_pos hc0 hΔ'_pos),
        mem_openHemisphere.mpr (by
        rw [coe_slerp_of_ne_neg hPQ'_neg, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, inner_sphericalTriangleNormal_left,
          inner_sphericalTriangleNormal_self, tripleProd_swap_first P.1 Q'.1 R.1, neg_sq,
          mul_zero, zero_add]; exact mul_pos hc1 hΔ'_pos)⟩
      refine ⟨U ∩ τ' ⁻¹' U, fun z hz ↦ ?_, hV_open, ⟨hyU, by
        change τ' (slerp P Q' lam) ∈ U; rwa [refl_norm_inv_fix _ (hsl_n' lam)]⟩⟩
      rcases lt_trichotomy 0 ⟪z.1, n'⟫ with hpos | hzero | hneg
      · exact Or.inl (Or.inl (hT'_sub (mem_sphericalTriangle_iff.mpr ⟨mem_openHemisphere.mp hz.1.1,
          by rw [sphericalTriangleNormal_swap]; exact mem_openHemisphere.mp hz.1.2, hpos⟩)))
      · have hexp := tripleProd_sq_smul_eq hli' z.1
        rw [show sphericalTriangleNormal R.1 P.1 Q'.1 = n' from rfl, ← hzero, zero_smul,
          add_zero] at hexp
        exact Or.inl (Or.inr (mem_slerp_Ioo_of_pos_comb hPQ'_ne hPQ'_neg (div_pos
          (mem_openHemisphere.mp hz.1.1) hΔ'_pos) (div_pos (mem_openHemisphere.mp hz.1.2) hΔ'_pos)
          (smul_inv_decomp hΔ'_pos hexp)))
      · exact Or.inr ⟨τ' z, hT'_sub (mem_sphericalTriangle_iff.mpr ⟨mem_openHemisphere.mp hz.2.1,
          by rw [sphericalTriangleNormal_swap]; exact mem_openHemisphere.mp hz.2.2,
          by rw [hτ'_inner]; linarith⟩), hτ'_inv z⟩
    · exact ⟨τ' '' D₁', fun z hz ↦ Or.inr hz, isOpen_image_sphereEquiv _ hD₁'_open, hy⟩
  have hD'_area : (σ D').toReal = 2 * (σ D₁').toReal := by
    have hG'_null : σ (slerp P Q' '' Ioo (0 : ℝ) 1) = 0 := measure_mono_null
      (fun _ ⟨lam, _, hEq⟩ ↦ hEq ▸ hsl_n' lam) (toSphere_volume_greatCircle_eq_zero hn'_ne)
    have hdisj1 : Disjoint D₁' (τ' '' D₁') := disjoint_left.mpr fun x h1 ⟨y, hy, hyx⟩ ↦ by
      subst hyx; have := mem_openHemisphere.mp (hD₁'_hemi h1)
      have := mem_openHemisphere.mp (hD₁'_hemi hy); rw [hτ'_inner] at *; linarith
    have h1 : σ D' = σ D₁' + σ (τ' '' D₁') := le_antisymm
      (by have := (measure_union_le (μ := σ) (D₁' ∪ slerp P Q' '' Ioo (0 : ℝ) 1) (τ' '' D₁')).trans
            (add_le_add (measure_union_le (μ := σ) D₁' (slerp P Q' '' Ioo (0 : ℝ) 1)) le_rfl)
          rwa [hG'_null, add_zero] at this)
      (by rw [← measure_union hdisj1 (isOpen_image_sphereEquiv _ hD₁'_open).measurableSet]
          exact measure_mono fun x hx ↦ hx.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr)
    have hτ'vol : σ (τ' '' D₁') = σ D₁' := toSphere_volume_image_sphereEquiv _ D₁'
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _), hτ'vol] at h2; linarith
  exact ⟨hD'_open, hτ'_D', hD'_area⟩

private lemma slerp_mem_of_chord_endpoints {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    (hDint : D = interior (closure D)) {n_G : E3} (hnG_ne : n_G ≠ 0) {O P Q y : S2}
    (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫ = 0) (hPQ : P ≠ Q)
    (hfr_G : frontier D ∩ {x : S2 | ⟪x.1, n_G⟫ = 0} = {P, Q})
    (hyD : y ∈ D) (hyG : ⟪y.1, n_G⟫ = 0) : y ∈ slerp P Q '' Ioo (0 : ℝ) 1 := by
  obtain ⟨A, B, _, _, _, _, _, hABn, _, hD_eq, hfr_eq⟩ :=
    convex_chord_inter_greatCircle hopen hcl hconv hDint hnG_ne hOD hOnG
  have hy_ab : y ∈ slerp A B '' Ioo (0 : ℝ) 1 := hD_eq ▸ ⟨hyD, hyG⟩
  have hP_in : P ∈ ({A, B} : Set S2) := (hfr_eq.symm.trans hfr_G).symm ▸ mem_insert P {Q}
  have hQ_in : Q ∈ ({A, B} : Set S2) :=
    (hfr_eq.symm.trans hfr_G).symm ▸ mem_insert_of_mem P (mem_singleton Q)
  simp only [mem_insert_iff, mem_singleton_iff] at hP_in hQ_in
  rcases hP_in with rfl | rfl <;> rcases hQ_in with rfl | rfl
  exacts [absurd rfl hPQ, hy_ab, by
    obtain ⟨t, ht, rfl⟩ := hy_ab; exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      (slerp_symm hABn (1 - t)).symm.trans (by ring_nf)⟩, absurd rfl hPQ]

private lemma ear_curve_of_arc {D D' : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    (hDint : D = interior (closure D)) {M s_R : ℝ} (hs_R : s_R ∈ Ioo 0 M) {α : ℝ → S2}
    {n_G : E3} (hnG_ne : n_G ≠ 0) {O A B R : S2} (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫ = 0)
    (hA_fr : A ∈ frontier D) (hR_fr : R ∈ frontier D) (hAnG : ⟪A.1, n_G⟫ = 0)
    (hRnG : 0 < ⟪R.1, n_G⟫) (hAB : A ≠ B) (hABn : A ≠ -B) (hAR_ne : A ≠ R) (hAR_neg : A ≠ -R)
    (hfr_G : frontier D ∩ {x : S2 | ⟪x.1, n_G⟫ = 0} = {A, B})
    (hli : LinearIndependent ℝ ![A.1, B.1, R.1]) (hT_sub_D : sphericalTriangle A B R ⊆ D)
    (hα0 : α 0 = A) (hαM : α M = B) (hαR : α s_R = R) (hα_inj : Set.InjOn α (Icc 0 M))
    (hα_lip : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, sphericalDist (α s) (α t) ≤ |s - t|)
    (hα_img : α '' Icc 0 M ⊆ frontier D)
    (hα_cov : ∀ y ∈ frontier D, 0 ≤ ⟪y.1, n_G⟫ → y ∈ α '' Icc 0 M)
    (e : E3 ≃ₗᵢ[ℝ] E3) (heR : e.sphereEquiv 1 R = R)
    (hE_sub : e.sphereEquiv 1 '' (D ∩ Metric.openHemisphere n_G ∩
      {x : S2 | ⟪x.1, sphericalTriangleNormal B.1 A.1 R.1⟫ ≤ 0}) ⊆ D') :
    let E : Set S2 := D ∩ Metric.openHemisphere n_G ∩
      {x : S2 | ⟪x.1, sphericalTriangleNormal B.1 A.1 R.1⟫ ≤ 0}
    ∃ (L₁ : ℝ) (α₁ : ℝ → S2), 0 < L₁ ∧ L₁ ≤ s_R ∧ α₁ 0 = e.sphereEquiv 1 A ∧ α₁ L₁ = R ∧
      (∀ s ∈ Icc 0 L₁, ∀ t ∈ Icc 0 L₁, sphericalDist (α₁ s) (α₁ t) ≤ |s - t|) ∧
      (∀ y ∈ (e.sphereEquiv 1 '' closure E) \ D', y ∈ α₁ '' Icc 0 L₁) ∧
      (∀ y ∈ slerp (e.sphereEquiv 1 A) R '' Ioo (0 : ℝ) 1, y ∉ D' → y ∈ α₁ '' Icc 0 L₁) := by
  intro E; set nRA : E3 := sphericalTriangleNormal B.1 A.1 R.1; have hΔ_pos := tripleProd_sq_pos hli
  by_cases hne : E.Nonempty
  · obtain ⟨hfr_RA, hslerp_AR⟩ :=
      chord_of_ear_nonempty hopen hcl hconv hDint hli hA_fr hR_fr hAnG hRnG hT_sub_D hne
    refine ⟨s_R, fun t ↦ e.sphereEquiv 1 (α t), hs_R.1, le_rfl,
      by dsimp only; rw [hα0], by dsimp only; rw [hαR, heR], fun s hs t ht ↦ by
        rw [sphericalDist_sphereEquiv]
        exact hα_lip s ⟨hs.1, hs.2.trans hs_R.2.le⟩ t ⟨ht.1, ht.2.trans hs_R.2.le⟩, ?_, ?_⟩
    · rintro y ⟨⟨x, hxcl, rfl⟩, hyD'⟩
      have hx_clD : x ∈ closure D := closure_mono (inter_subset_left.trans inter_subset_left) hxcl
      have hx_nG : 0 ≤ ⟪x.1, n_G⟫ := closure_minimal (fun z (hz : z ∈ E) ↦
        (mem_openHemisphere.mp hz.1.2).le)
        (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)) hxcl
      have hx_nRA : ⟪x.1, nRA⟫ ≤ 0 := closure_minimal (fun z (hz : z ∈ E) ↦ hz.2)
        (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const) hxcl
      have hx_notD : x ∉ D := fun hxD ↦ by
        rcases eq_or_lt_of_le hx_nG with h0 | hpos
        · obtain ⟨lam, hlam, rfl⟩ := slerp_mem_of_chord_endpoints hopen hcl hconv hDint hnG_ne
            hOD hOnG hAB hfr_G hxD h0.symm
          have hc1 := (slerpCoeff_pos_of_ne_of_ne_neg hAB hABn hlam).2
          rw [coe_slerp_of_ne_neg hABn, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_sphericalTriangleNormal_left, inner_sphericalTriangleNormal_self,
            tripleProd_swap_first A.1 B.1 R.1, neg_sq] at hx_nRA; nlinarith
        · exact hyD' (hE_sub ⟨x, ⟨⟨hxD, mem_openHemisphere.mpr hpos⟩, hx_nRA⟩, rfl⟩)
      obtain ⟨u, hu, rfl⟩ := hα_cov x ⟨hx_clD, by rwa [hopen.interior_eq]⟩ hx_nG
      by_cases hu_sR : u ≤ s_R; · exact ⟨u, ⟨hu.1, hu_sR⟩, rfl⟩
      push Not at hu_sR
      have hcont : ContinuousOn (fun t ↦ ⟪(α t).1, nRA⟫) (Icc u M) :=
        (continuous_subtype_val.comp_continuousOn (continuousOn_of_sphericalDist_lip fun s hs t ht ↦
          hα_lip s ⟨hu.1.trans hs.1, hs.2⟩ t ⟨hu.1.trans ht.1, ht.2⟩)).inner continuousOn_const
      have hB_pos : 0 < ⟪(α M).1, nRA⟫ := by rw [hαM, inner_sphericalTriangleNormal_self,
        tripleProd_swap_first A.1 B.1 R.1, neg_sq]; exact hΔ_pos
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc hu.2 hcont ⟨hx_nRA, hB_pos.le⟩
      rcases (hfr_RA ▸ ⟨hα_img ⟨w, ⟨hu.1.trans hw.1, hw.2⟩, rfl⟩, hw0⟩ :
          α w ∈ ({A, R} : Set S2)) with hA | hR
      · linarith [hα_inj ⟨hu.1.trans hw.1, hw.2⟩ ⟨le_rfl, by linarith [hs_R.1, hs_R.2]⟩
          (hA.trans hα0.symm), hs_R.1, hw.1]
      · linarith [hα_inj ⟨hu.1.trans hw.1, hw.2⟩ ⟨hs_R.1.le, hs_R.2.le⟩
          (hR.trans hαR.symm), hw.1]
    · rintro y ⟨lam, hlam, rfl⟩ hyD'
      exact False.elim (hyD' (hE_sub ⟨slerp A R lam, hslerp_AR ⟨lam, hlam, rfl⟩,
        by rw [slerp_sphereEquiv e hAR_neg, heR]⟩))
  · rw [not_nonempty_iff_eq_empty] at hne; set A' : S2 := e.sphereEquiv 1 A
    have hA'R_ne : A' ≠ R := fun h ↦ hAR_ne ((e.sphereEquiv 1).injective (h.trans heR.symm))
    have hA'R_neg : A' ≠ -R := fun h ↦ hAR_neg (Subtype.ext (by
      have h0 : ((e.sphereEquiv 1 A : S2) : E3) = -(R : E3) := congrArg Subtype.val h
      have heR' : e R.1 = R.1 := by
        simpa only [LinearIsometryEquiv.coe_sphereEquiv_apply] using congrArg Subtype.val heR
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← heR', ← map_neg] at h0
      exact e.injective h0))
    set d₁ : ℝ := sphericalDist A' R
    have hd₁_eq : d₁ = sphericalDist A R := by
      dsimp only [d₁, A']; conv_lhs => rw [← heR]; exact sphericalDist_sphereEquiv e A R
    have hd₁_pos : 0 < d₁ := (show d₁ = Real.arccos ⟪A'.1, R.1⟫ from sphericalDist_def A' R) ▸
      (arccos_inner_pos_of_ne_of_ne_neg hA'R_ne hA'R_neg).1
    have hd₁_le : d₁ ≤ s_R := by
      rw [hd₁_eq]; have h := hα_lip 0 ⟨le_rfl, by linarith [hs_R.1, hs_R.2]⟩
        s_R ⟨hs_R.1.le, hs_R.2.le⟩; rwa [hα0, hαR, zero_sub, abs_neg, abs_of_pos hs_R.1] at h
    refine ⟨d₁, fun t ↦ slerp A' R (t / d₁), hd₁_pos, hd₁_le,
      by dsimp only; rw [zero_div, slerp_zero],
      by dsimp only; rw [div_self hd₁_pos.ne', slerp_one hA'R_neg],
      sphericalDist_slerp_unitSpeed hA'R_ne hA'R_neg,
      fun y ⟨hycl, _⟩ ↦ by rw [hne, closure_empty, image_empty] at hycl; exact False.elim hycl,
      fun y ⟨lam, hlam, hEq⟩ _ ↦ ⟨lam * d₁, ⟨by nlinarith [hlam.1], by nlinarith [hlam.2]⟩,
        by dsimp only; rw [mul_div_cancel_right₀ lam hd₁_pos.ne', hEq]⟩⟩

private lemma closure_sphericalTriangle_cases {P Q' R y : S2}
    (hli' : LinearIndependent ℝ ![P.1, Q'.1, R.1]) (hycl : y ∈ closure (sphericalTriangle P Q' R))
    (hy_not : y ∉ sphericalTriangle P Q' R) :
    y = P ∨ y = Q' ∨ y = R ∨ y ∈ slerp P Q' '' Ioo (0 : ℝ) 1 ∨
      y ∈ slerp P R '' Ioo (0 : ℝ) 1 ∨ y ∈ slerp R Q' '' Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨hPQ'_ne, hPQ'_neg⟩, ⟨hQ'R_ne, hQ'R_neg⟩, ⟨hRP_ne, hRP_neg⟩⟩ :=
    ne_and_ne_neg_of_li3_s2 hli'
  have hPR_neg : P ≠ -R := fun h ↦ hRP_neg (neg_eq_iff_eq_neg.mp h.symm)
  set nRQ' := sphericalTriangleNormal P.1 Q'.1 R.1; set nRP' := sphericalTriangleNormal Q'.1 P.1 R.1
  set n' := sphericalTriangleNormal R.1 P.1 Q'.1; have hΔ'_pos := tripleProd_sq_pos hli'
  have hcl : ∀ v : E3, IsClosed {z : S2 | 0 ≤ ⟪z.1, v⟫} :=
    fun _ ↦ isClosed_le continuous_const (continuous_subtype_val.inner continuous_const)
  have h_nRQ' : 0 ≤ ⟪y.1, nRQ'⟫ := closure_minimal
    (fun z (hz : z ∈ sphericalTriangle P Q' R) ↦ (mem_sphericalTriangle_iff.mp hz).1.le)
    (hcl _) hycl
  have h_nRP' : 0 ≤ ⟪y.1, nRP'⟫ := closure_minimal (fun z (hz : z ∈ sphericalTriangle P Q' R) ↦
    by have h := (mem_sphericalTriangle_iff.mp hz).2.1; rw [sphericalTriangleNormal_swap] at h
       exact h.le) (hcl _) hycl
  have h_n' : 0 ≤ ⟪y.1, n'⟫ := closure_minimal
    (fun z (hz : z ∈ sphericalTriangle P Q' R) ↦ (mem_sphericalTriangle_iff.mp hz).2.2.le)
    (hcl _) hycl
  have hnot_all : ¬(0 < ⟪y.1, nRQ'⟫ ∧ 0 < ⟪y.1, nRP'⟫ ∧ 0 < ⟪y.1, n'⟫) := fun ⟨h1, _, h3⟩ ↦
    hy_not (mem_sphericalTriangle_iff.mpr ⟨h1, by rwa [sphericalTriangleNormal_swap], h3⟩)
  have hexp := tripleProd_sq_smul_eq hli' y.1
  rcases eq_or_lt_of_le h_n' with h0 | hpos_n'
  · rw [show sphericalTriangleNormal R.1 P.1 Q'.1 = n' from rfl, ← h0, zero_smul, add_zero] at hexp
    rcases eq_or_lt_of_le h_nRQ' with h0a | hpos_a
    · rw [show sphericalTriangleNormal P.1 Q'.1 R.1 = nRQ' from rfl, ← h0a, zero_smul, zero_add]
        at hexp; exact Or.inr (Or.inl (s2_eq_of_pos_smul_eq hΔ'_pos h_nRP' hexp))
    · rcases eq_or_lt_of_le h_nRP' with h0b | hpos_b
      · rw [show sphericalTriangleNormal Q'.1 P.1 R.1 = nRP' from rfl, ← h0b, zero_smul, add_zero]
          at hexp; exact Or.inl (s2_eq_of_pos_smul_eq hΔ'_pos hpos_a.le hexp)
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_slerp_Ioo_of_pos_comb hPQ'_ne hPQ'_neg
          (div_pos hpos_a hΔ'_pos) (div_pos hpos_b hΔ'_pos) (smul_inv_decomp hΔ'_pos hexp)))))
  · rcases eq_or_lt_of_le h_nRP' with h0b | hpos_b
    · rw [show sphericalTriangleNormal Q'.1 P.1 R.1 = nRP' from rfl, ← h0b, zero_smul, add_zero]
        at hexp
      rcases eq_or_lt_of_le h_nRQ' with h0a | hpos_a
      · rw [show sphericalTriangleNormal P.1 Q'.1 R.1 = nRQ' from rfl, ← h0a, zero_smul, zero_add]
          at hexp; exact Or.inr (Or.inr (Or.inl (s2_eq_of_pos_smul_eq hΔ'_pos hpos_n'.le hexp)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_slerp_Ioo_of_pos_comb hRP_ne.symm hPR_neg
          (div_pos hpos_a hΔ'_pos) (div_pos hpos_n' hΔ'_pos) (smul_inv_decomp hΔ'_pos hexp))))))
    · have h0a : ⟪y.1, nRQ'⟫ = 0 :=
        le_antisymm (not_lt.mp fun hpos_a ↦ hnot_all ⟨hpos_a, hpos_b, hpos_n'⟩) h_nRQ'
      rw [show sphericalTriangleNormal P.1 Q'.1 R.1 = nRQ' from rfl, h0a, zero_smul, zero_add,
        add_comm] at hexp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_slerp_Ioo_of_pos_comb hQ'R_ne.symm
        (fun h ↦ hQ'R_neg (by rw [h, neg_neg])) (div_pos hpos_n' hΔ'_pos)
        (div_pos hpos_b hΔ'_pos) (smul_inv_decomp hΔ'_pos hexp))))))

private lemma hinge_frontier_covered {P Q' R : S2} (hli' : LinearIndependent ℝ ![P.1, Q'.1, R.1])
    {E_PR E_RQ D₁' D' : Set S2} {g : E3 ≃ₗᵢ[ℝ] E3}
    (hD₁'_eq : D₁' = E_PR ∪ sphericalTriangle P Q' R ∪ (g.sphereEquiv 1 '' E_RQ))
    (hD'_eq : D' = D₁' ∪ (slerp P Q' '' Ioo (0 : ℝ) 1) ∪
      (reflOn (sphericalTriangleNormal R.1 P.1 Q'.1) '' D₁'))
    (hD₁'_hemi : D₁' ⊆ Metric.openHemisphere (sphericalTriangleNormal R.1 P.1 Q'.1))
    (hD'_open : IsOpen D') (hτ'_D' : reflOn (sphericalTriangleNormal R.1 P.1 Q'.1) '' D' = D')
    {L₁ L₂ : ℝ} (hL₁_pos : 0 < L₁) (hL₂_pos : 0 < L₂) {α₁ α₂ : ℝ → S2} (hα₁0 : α₁ 0 = P)
    (hα₁L₁ : α₁ L₁ = R)
    (hα₁_lip : ∀ s ∈ Icc 0 L₁, ∀ t ∈ Icc 0 L₁, sphericalDist (α₁ s) (α₁ t) ≤ |s - t|)
    (hα₁_cl : ∀ y ∈ closure E_PR \ D', y ∈ α₁ '' Icc 0 L₁)
    (hα₁_sl : ∀ y ∈ slerp P R '' Ioo (0 : ℝ) 1, y ∉ D' → y ∈ α₁ '' Icc 0 L₁)
    (hα₂0 : α₂ 0 = R) (hα₂L₂ : α₂ L₂ = Q')
    (hα₂_lip : ∀ s ∈ Icc 0 L₂, ∀ t ∈ Icc 0 L₂, sphericalDist (α₂ s) (α₂ t) ≤ |s - t|)
    (hα₂_cl : ∀ y ∈ (g.sphereEquiv 1 '' closure E_RQ) \ D', y ∈ α₂ '' Icc 0 L₂)
    (hα₂_sl : ∀ y ∈ slerp R Q' '' Ioo (0 : ℝ) 1, y ∉ D' → y ∈ α₂ '' Icc 0 L₂) :
    ∃ γ : ℝ → S2, γ 0 = γ (2 * (L₁ + L₂)) ∧ (∀ s ∈ Icc 0 (2 * (L₁ + L₂)),
      ∀ t ∈ Icc 0 (2 * (L₁ + L₂)), sphericalDist (γ s) (γ t) ≤ |s - t|) ∧
      frontier D' ⊆ γ '' Icc 0 (2 * (L₁ + L₂)) := by
  obtain ⟨⟨_, hPQ'_neg⟩, _, _⟩ := ne_and_ne_neg_of_li3_s2 hli'
  set n' : E3 := sphericalTriangleNormal R.1 P.1 Q'.1
  let τ' := (Submodule.reflection (ℝ ∙ (‖n'‖⁻¹ • n'))ᗮ).sphereEquiv 1
  have hn'_ne : n' ≠ 0 := sphericalTriangleNormal_ne_zero hli'
  have hτ'_inv : ∀ x : S2, τ' (τ' x) = x := refl_sphereEquiv_involutive (‖n'‖⁻¹ • n')
  have hτ'_inner : ∀ x : S2, ⟪(τ' x).1, n'⟫ = -⟪x.1, n'⟫ := refl_norm_inv_inner hn'_ne
  set M : ℝ := L₁ + L₂; have hM_pos : 0 < M := add_pos hL₁_pos hL₂_pos
  let β : ℝ → S2 := fun t ↦ if t ≤ L₁ then α₁ t else α₂ (t - L₁)
  have hβ0 : β 0 = P := by dsimp [β]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hL₁_pos.le h, hα₁0]
  have hβM : β M = Q' := by
    dsimp [β]; rw [ite_eq_right_iff.mpr fun h ↦ by dsimp [M] at h; linarith,
      show M - L₁ = L₂ by dsimp [M]; ring, hα₂L₂]
  have hβ_lip : ∀ s ∈ Icc 0 M, ∀ t ∈ Icc 0 M, sphericalDist (β s) (β t) ≤ |s - t| :=
    lipschitz_glue hL₁_pos.le (by dsimp [M]; linarith) hα₁_lip (fun s hs t ht ↦ by
      have h := hα₂_lip (s - L₁) ⟨by linarith [hs.1], by dsimp [M] at hs; linarith [hs.2]⟩
        (t - L₁) ⟨by linarith [ht.1], by dsimp [M] at ht; linarith [ht.2]⟩
      rwa [sub_sub_sub_cancel_right] at h) (by rw [sub_self, hα₁L₁, hα₂0])
  have hβ_cov_α₁ : α₁ '' Icc 0 L₁ ⊆ β '' Icc 0 M := fun y ⟨t, ht, hEq⟩ ↦
    ⟨t, ⟨ht.1, ht.2.trans (by dsimp [M]; linarith)⟩,
      by dsimp [β]; rwa [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]⟩
  have hβ_cov_α₂ : α₂ '' Icc 0 L₂ ⊆ β '' Icc 0 M := fun y ⟨t, ht, hEq⟩ ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · exact ⟨L₁, ⟨hL₁_pos.le, by dsimp [M]; linarith⟩,
        by dsimp [β]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hα₁L₁, ← hα₂0, hEq]⟩
    · exact ⟨L₁ + t, ⟨by linarith, by dsimp [M]; linarith [ht.2]⟩,
        by dsimp [β]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith, add_sub_cancel_left, hEq]⟩
  let γ : ℝ → S2 := fun t ↦ if t ≤ M then β t else τ' (β (2 * M - t))
  have hγ0 : γ 0 = γ (2 * M) := by
    dsimp [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hM_pos.le h,
      ite_eq_right_iff.mpr fun h ↦ by linarith, sub_self, hβ0,
      refl_norm_inv_fix P (inner_sphericalTriangleNormal_left _ _ _)]
  have hγ_lip : ∀ s ∈ Icc 0 (2 * M), ∀ t ∈ Icc 0 (2 * M), sphericalDist (γ s) (γ t) ≤ |s - t| :=
    lipschitz_glue hM_pos.le (by linarith) hβ_lip (fun s hs t ht ↦ by
      rw [sphericalDist_sphereEquiv]
      have h := hβ_lip (2 * M - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        (2 * M - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [show 2 * M - s - (2 * M - t) = -(s - t) by ring, abs_neg] at h)
      (by rw [show 2 * M - M = M by ring, hβM,
            refl_norm_inv_fix Q' (inner_sphericalTriangleNormal_right _ _ _)])
  have hfr_pos : ∀ y ∈ frontier D', 0 ≤ ⟪y.1, n'⟫ → y ∈ β '' Icc 0 M := fun y hy hy_nn ↦ by
    have hy_notD' : y ∉ D' := hD'_open.interior_eq ▸ hy.2
    have hy_in_clD₁' : y ∈ closure D₁' ∨ y = P ∨ y = Q' := by
      rcases (by have h := hy.1; rwa [hD'_eq, closure_union, closure_union] at h :
          y ∈ closure D₁' ∪ closure (slerp P Q' '' Ioo (0 : ℝ) 1) ∪ closure (τ' '' D₁')) with
          (h1 | h2) | h3
      · exact Or.inl h1
      · have hcl_sl : closure (slerp P Q' '' Ioo (0 : ℝ) 1) ⊆ slerp P Q' '' Icc (0 : ℝ) 1 :=
          closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image_of_continuousOn
            (continuous_iff_continuousAt.mpr fun t ↦ (continuousAt_slerp hPQ'_neg t).comp_of_eq
              (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
              rfl).continuousOn).isClosed
        obtain ⟨t, ht, rfl⟩ := hcl_sl h2
        rcases eq_or_lt_of_le ht.1 with rfl | h0; · exact Or.inr (Or.inl (slerp_zero P Q'))
        rcases eq_or_lt_of_le ht.2 with rfl | h1
        exacts [Or.inr (Or.inr (slerp_one hPQ'_neg)),
          False.elim (hy_notD' (hD'_eq ▸ Or.inl (Or.inr ⟨t, ⟨h0, h1⟩, rfl⟩)))]
      · have hy_le0 : ⟪y.1, n'⟫ ≤ 0 := closure_minimal (t := {z : S2 | ⟪z.1, n'⟫ ≤ 0})
          (by rintro z ⟨w, hw, rfl⟩; change ⟪(τ' w).1, n'⟫ ≤ 0; rw [hτ'_inner]
              linarith [mem_openHemisphere.mp (hD₁'_hemi hw)])
          (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const) h3
        rw [← image_closure_sphereEquiv] at h3; obtain ⟨z, hz, hzy⟩ := h3
        exact Or.inl ((by rw [← hτ'_inv z, hzy,
          refl_norm_inv_fix y (le_antisymm hy_le0 hy_nn)] : z = y) ▸ hz)
    rcases hy_in_clD₁' with hycl | rfl | rfl
    · rw [hD₁'_eq, closure_union, closure_union, ← image_closure_sphereEquiv] at hycl
      rcases hycl with (h1 | h2) | h3
      · exact hβ_cov_α₁ (hα₁_cl y ⟨h1, hy_notD'⟩)
      · have hy_notT' : y ∉ sphericalTriangle P Q' R := fun hT' ↦
          hy_notD' (hD'_eq ▸ Or.inl (Or.inl (hD₁'_eq ▸ Or.inl (Or.inr hT'))))
        rcases closure_sphericalTriangle_cases hli' h2 hy_notT' with
          rfl | rfl | rfl | hPQ' | hPR | hRQ'
        exacts [⟨0, ⟨le_rfl, hM_pos.le⟩, hβ0⟩, ⟨M, ⟨hM_pos.le, le_rfl⟩, hβM⟩,
          hβ_cov_α₁ ⟨L₁, ⟨hL₁_pos.le, le_rfl⟩, hα₁L₁⟩,
          False.elim (hy_notD' (hD'_eq ▸ Or.inl (Or.inr hPQ'))),
          hβ_cov_α₁ (hα₁_sl y hPR hy_notD'), hβ_cov_α₂ (hα₂_sl y hRQ' hy_notD')]
      · exact hβ_cov_α₂ (hα₂_cl y ⟨h3, hy_notD'⟩)
    exacts [⟨0, ⟨le_rfl, hM_pos.le⟩, hβ0⟩, ⟨M, ⟨hM_pos.le, le_rfl⟩, hβM⟩]
  refine ⟨γ, hγ0, hγ_lip, fun y hy ↦ ?_⟩
  by_cases hy_nn : 0 ≤ ⟪y.1, n'⟫
  · obtain ⟨t, ht, rfl⟩ := hfr_pos y hy hy_nn
    exact ⟨t, ⟨ht.1, by linarith [ht.2]⟩,
      by dsimp [γ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]⟩
  · push Not at hy_nn
    have hτ'y_fr : τ' y ∈ frontier D' := by
      rw [← congrArg frontier hτ'_D', ← image_frontier_sphereEquiv]; exact mem_image_of_mem _ hy
    obtain ⟨t, ht, htEq⟩ := hfr_pos (τ' y) hτ'y_fr (by rw [hτ'_inner]; linarith)
    refine ⟨2 * M - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩; dsimp [γ]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have h1 : ⟪(β M).1, n'⟫ = 0 := by rw [hβM]; exact inner_sphericalTriangleNormal_right _ _ _
      rw [htEq, hτ'_inner] at h1; linarith
    · rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
        show 2 * M - (2 * M - t) = t by ring, htEq, hτ'_inv]

private lemma continuous_cross_const_left (a : E3) {f : ℝ → E3} (hf : Continuous f) :
    Continuous (fun δ ↦ a.cross (f δ)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [change Continuous (fun δ ↦ a.ofLp 1 * (f δ).ofLp 2 - a.ofLp 2 * (f δ).ofLp 1);
      change Continuous (fun δ ↦ a.ofLp 2 * (f δ).ofLp 0 - a.ofLp 0 * (f δ).ofLp 2);
      change Continuous (fun δ ↦ a.ofLp 0 * (f δ).ofLp 1 - a.ofLp 1 * (f δ).ofLp 0)] <;> fun_prop)

private lemma halfspace_open_of_perp {A B R : S2} (hli : LinearIndependent ℝ ![A.1, B.1, R.1])
    {v u : E3} (hvA : ⟪A.1, v⟫ = 0) (huA : ⟪A.1, u⟫ = 0) (hBv : 0 < ⟪B.1, v⟫) (hRv : 0 ≤ ⟪R.1, v⟫)
    (hRu : 0 < ⟪R.1, u⟫) (hdet : ⟪R.1, v⟫ * ⟪B.1, u⟫ < ⟪R.1, u⟫ * ⟪B.1, v⟫)
    {x : S2} (hxv : 0 < ⟪x.1, v⟫) (hxm : ⟪x.1, sphericalTriangleNormal B.1 A.1 R.1⟫ < 0) :
    0 < ⟪x.1, u⟫ := by
  have hΔ := tripleProd_sq_pos hli
  have hxv_eq := congrArg (⟪·, v⟫) (tripleProd_sq_smul_eq hli x.1)
  have hxu_eq := congrArg (⟪·, u⟫) (tripleProd_sq_smul_eq hli x.1)
  simp only [real_inner_smul_left, inner_add_left, hvA, huA, mul_zero, zero_add] at hxv_eq hxu_eq
  have hRv_pos : 0 < ⟪R.1, v⟫ := by
    by_contra hle; have h0 : ⟪R.1, v⟫ = 0 := le_antisymm (not_lt.mp hle) hRv
    rw [h0, mul_zero, add_zero] at hxv_eq; nlinarith
  have hcomb : (EuclideanSpace.tripleProd A.1 B.1 R.1) ^ 2 * ⟪R.1, v⟫ * ⟪x.1, u⟫ = ⟪R.1, u⟫ *
      ((EuclideanSpace.tripleProd A.1 B.1 R.1) ^ 2 * ⟪x.1, v⟫) + (-⟪x.1, sphericalTriangleNormal
      B.1 A.1 R.1⟫) * (⟪R.1, u⟫ * ⟪B.1, v⟫ - ⟪R.1, v⟫ * ⟪B.1, u⟫) := by
    linear_combination ⟪R.1, v⟫ * hxu_eq - ⟪R.1, u⟫ * hxv_eq
  nlinarith [mul_pos hRu (mul_pos hΔ hxv), mul_pos (neg_pos.mpr hxm) (sub_pos.mpr hdet),
    mul_pos hΔ hRv_pos]

private lemma sep_halfspace_rotation {e₁ e₂ n_H n_RQ y x : E3} {γ δ lamP lamQ : ℝ}
    (hγ0 : 0 < γ) (hγpi : γ < Real.pi) (hδ0 : 0 < δ) (hδγ : δ < γ) (hlamP : 0 < lamP)
    (hlamQ : 0 < lamQ) (hnH : n_H = ⟪e₁, n_H⟫ • e₁ + ⟪e₂, n_H⟫ • e₂) (hh1 : 0 ≤ ⟪e₁, n_H⟫)
    (hD_nonneg : 0 ≤ ⟪e₁, n_H⟫ * Real.cos γ + ⟪e₂, n_H⟫ * Real.sin γ)
    (hnRQ : n_RQ = lamQ • (Real.sin γ • e₁ - Real.cos γ • e₂))
    (hy : y = lamP • ((-Real.sin δ) • e₁ + Real.cos δ • e₂)) (hxH : 0 < ⟪x, n_H⟫)
    (hxQ : ⟪x, n_RQ⟫ < 0) : 0 < ⟪x, y⟫ := by
  set h1 := ⟪e₁, n_H⟫; set h2 := ⟪e₂, n_H⟫; set D := h1 * Real.cos γ + h2 * Real.sin γ
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (lt_trans hδγ hγpi)
  have hsinγδ : 0 < Real.sin (γ - δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases eq_or_lt_of_le hD_nonneg with hD0 | hDpos
  · have hnH_eq : n_H = (h1 / (lamQ * Real.sin γ)) • n_RQ := by
      rw [hnH, hnRQ, smul_smul, smul_sub, smul_smul, smul_smul, show h1 / (lamQ * Real.sin γ) *
        lamQ * Real.sin γ = h1 by field_simp, sub_eq_add_neg, ← neg_smul,
        show -(h1 / (lamQ * Real.sin γ) * lamQ * Real.cos γ) = h2 by field_simp; linarith]
    have hcoeff : 0 ≤ h1 / (lamQ * Real.sin γ) := div_nonneg hh1 (by positivity)
    rw [hnH_eq, inner_smul_right] at hxH; nlinarith
  · set α := lamP * Real.sin (γ - δ) / D
    set β := lamP * (h1 * Real.sin (γ - δ) + D * Real.sin δ) / (D * Real.sin γ * lamQ)
    have hα_pos : 0 < α := by positivity
    have hβ_pos : 0 < β := by
      have : 0 < h1 * Real.sin (γ - δ) + D * Real.sin δ := by nlinarith
      positivity
    have hy_comb : y = α • n_H + β • (-n_RQ) := by
      rw [hy, hnH, hnRQ, smul_neg, smul_add, smul_smul, smul_smul, smul_smul, smul_sub,
        smul_smul, smul_smul, neg_sub, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul]
      have h1_eq : α * h1 + -(β * lamQ * Real.sin γ) = lamP * (-Real.sin δ) := by
        simp only [α, β]; field_simp; ring
      have h2_eq : α * h2 + β * lamQ * Real.cos γ = lamP * Real.cos δ := by
        simp only [α, β]; have hD_def : h2 * Real.sin γ = D - h1 * Real.cos γ := by simp [D]
        field_simp; linear_combination Real.sin (γ - δ) * hD_def + D * Real.sin_sub γ δ
      rw [show (α * h1) • e₁ + (α * h2) • e₂ + ((β * lamQ * Real.cos γ) • e₂ +
        (-(β * lamQ * Real.sin γ)) • e₁) = (α * h1 + -(β * lamQ * Real.sin γ)) • e₁ +
        (α * h2 + β * lamQ * Real.cos γ) • e₂ by module, h1_eq, h2_eq]
    rw [hy_comb, inner_add_right, inner_smul_right, inner_smul_right, inner_neg_right]; nlinarith

private lemma exists_hinge_rotation {P Q R : S2} (hli : LinearIndependent ℝ ![P.1, Q.1, R.1])
    (hgt : ⟪(slerp P Q (1 / 2) : E3), P.1⟫ < ⟪(slerp P Q (1 / 2) : E3), R.1⟫) {v_P v_Q n_H : E3}
    (hvP_P : ⟪P.1, v_P⟫ = 0) (hvP_Q : 0 < ⟪Q.1, v_P⟫) (hvP_R : 0 ≤ ⟪R.1, v_P⟫)
    (hvQ_Q : ⟪Q.1, v_Q⟫ = 0) (hvQ_P : 0 < ⟪P.1, v_Q⟫) (hvQ_R : 0 ≤ ⟪R.1, v_Q⟫)
    (hnH_R : ⟪R.1, n_H⟫ = 0) (hnH_P : 0 ≤ ⟪P.1, n_H⟫) (hnH_Q : 0 ≤ ⟪Q.1, n_H⟫)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E3 ≃ₗᵢ[ℝ] E3, let Q' := g.sphereEquiv 1 Q
      g.sphereEquiv 1 R = R ∧ LinearIndependent ℝ ![P.1, Q'.1, R.1] ∧
      sphericalTriangleExcess P Q R < sphericalTriangleExcess P Q' R ∧
      sphericalTriangleExcess P Q' R - sphericalTriangleExcess P Q R < ε ∧
      (∃ c : ℝ, 0 < c ∧ sphericalTriangleNormal Q.1 P.1 R.1 =
        c • sphericalTriangleNormal Q'.1 P.1 R.1) ∧
      (∃ c : ℝ, 0 < c ∧ g (sphericalTriangleNormal P.1 Q.1 R.1) =
        c • sphericalTriangleNormal P.1 Q'.1 R.1) ∧
      (∀ x : S2, 0 < ⟪x.1, v_P⟫ → ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ < 0 →
        0 < ⟪x.1, sphericalTriangleNormal R.1 P.1 Q'.1⟫) ∧
      (∀ x : S2, 0 < ⟪x.1, v_Q⟫ → ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0 →
        0 < ⟪(g.sphereEquiv 1 x).1, sphericalTriangleNormal R.1 P.1 Q'.1⟫) ∧
      (∀ x : S2, 0 < ⟪x.1, n_H⟫ → ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0 →
        0 < ⟪(g.sphereEquiv 1 x).1, sphericalTriangleNormal Q.1 P.1 R.1⟫) := by
  obtain ⟨_, ⟨hQR, hQRn⟩, ⟨hRP, hRPn⟩⟩ := ne_and_ne_neg_of_li3_s2 hli
  have hIoo {x y : S2} (h1 : x ≠ y) (h2 : x ≠ -y) :
      InnerProductGeometry.angle x.1 y.1 ∈ Ioo 0 Real.pi := by
    simpa [InnerProductGeometry.angle, norm_coe_s2] using arccos_inner_pos_of_ne_of_ne_neg h1 h2
  have ha := hIoo (Ne.symm hRP) (fun h ↦ hRPn (neg_eq_iff_eq_neg.mp h.symm))
  have hb := hIoo (Ne.symm hQR) (fun h ↦ hQRn (neg_eq_iff_eq_neg.mp h.symm))
  set a := InnerProductGeometry.angle P.1 R.1; set b := InnerProductGeometry.angle R.1 Q.1
  set γ := sphericalAngle P R Q; set Δ := EuclideanSpace.tripleProd P.1 Q.1 R.1
  set s : ℝ := if 0 < Δ then 1 else -1
  have hsin_a : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have hsin_b : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have hΔ_ne : Δ ≠ 0 := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli
  have hγ_mem : γ ∈ Ioo 0 Real.pi := by
    have hsinγ : 0 < Real.sin γ := by nlinarith only [abs_pos.mpr hΔ_ne,
      abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle hli, mul_pos hsin_a hsin_b]
    exact ⟨lt_of_le_of_ne (angle_nonneg _ _) fun h0 ↦
        by rw [← h0, Real.sin_zero] at hsinγ; linarith,
      lt_of_le_of_ne (angle_le_pi _ _) fun hpi ↦ by rw [hpi, Real.sin_pi] at hsinγ; linarith⟩
  have hs_sq : s ^ 2 = 1 := by simp only [s]; split_ifs <;> norm_num
  have hs_mul_Δ : s * Δ = |Δ| := by
    simp only [s]; split_ifs with h
    exacts [by rw [one_mul, abs_of_pos h],
      by rw [neg_one_mul, abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hΔ_ne)]]
  set uP := P.1 - ⟪R.1, P.1⟫ • R.1; set uQ := Q.1 - ⟪R.1, Q.1⟫ • R.1
  have hnorm_proj (X : S2) :
      ‖X.1 - ⟪R.1, X.1⟫ • R.1‖ = Real.sin (InnerProductGeometry.angle R.1 X.1) := by
    have hsq : ‖X.1 - ⟪R.1, X.1⟫ • R.1‖ ^ 2 =
        Real.sin (InnerProductGeometry.angle R.1 X.1) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_coe_s2 X, norm_coe_s2 R, mul_one,
        sq_abs, inner_smul_right, real_inner_comm R.1 X.1, inner_eq_cos_angle_s2 R X]
      linarith [Real.sin_sq_add_cos_sq (InnerProductGeometry.angle R.1 X.1)]
    nlinarith [norm_nonneg (X.1 - ⟪R.1, X.1⟫ • R.1), sin_angle_nonneg R.1 X.1]
  have hnuP : ‖uP‖ = Real.sin a := by simpa [uP, a, angle_comm] using hnorm_proj P
  have hnuQ : ‖uQ‖ = Real.sin b := hnorm_proj Q
  obtain ⟨e₁, he₁_def⟩ : ∃ e₁ : E3, e₁ = (Real.sin a)⁻¹ • uP := ⟨_, rfl⟩
  obtain ⟨e₂, he₂_def⟩ : ∃ e₂ : E3, e₂ = s • R.1.cross e₁ := ⟨_, rfl⟩
  have he₁ : ‖e₁‖ = 1 := by rw [he₁_def, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hsin_a), hnuP, inv_mul_cancel₀ hsin_a.ne']
  have hRe₁ : ⟪R.1, e₁⟫ = 0 := by simp [he₁_def, uP, inner_smul_right, inner_sub_right]
  have he₂ : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by rw [he₂_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      hs_sq, one_mul, EuclideanSpace.norm_sq_cross, norm_coe_s2 R, he₁, hRe₁]; ring
    nlinarith [norm_nonneg e₂]
  have hRe₂ : ⟪R.1, e₂⟫ = 0 := by simp [he₂_def, inner_smul_right, EuclideanSpace.inner_self_cross]
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by simp [he₂_def, inner_smul_right, EuclideanSpace.inner_cross_self]
  have hRcross_e₁ : R.1.cross e₁ = s • e₂ := by
    simp only [he₂_def, smul_smul, show s * s = 1 by nlinarith [hs_sq], one_smul]
  have hRcross_e₂ : R.1.cross e₂ = (-s) • e₁ := by simp only [he₂_def,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_cross_right, hRe₁, inner_self_s2 R,
    zero_smul, one_smul, zero_sub, smul_neg, ← neg_smul]
  have huP_eq : uP = Real.sin a • e₁ := by
    rw [he₁_def, smul_smul, mul_inv_cancel₀ hsin_a.ne', one_smul]
  have hcross_sub (u v w : E3) : u.cross (v - w) = u.cross v - u.cross w := by
    rw [sub_eq_add_neg, EuclideanSpace.cross_add_right, ← neg_one_smul ℝ w,
      EuclideanSpace.cross_smul_right]; module
  have hcrP : R.1.cross uP = R.1.cross P.1 := by
    simp [uP, hcross_sub, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self]
  have he₁_uQ : ⟪e₁, uQ⟫ = Real.sin b * Real.cos γ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm uP uQ
    rw [hnuP, hnuQ, show angle uP uQ = γ from (sphericalAngle_def P R Q).symm] at h
    rw [he₁_def, inner_smul_left, RCLike.conj_to_real, ← h]; field_simp
  have he₂_uQ : ⟪e₂, uQ⟫ = Real.sin b * Real.sin γ := by
    have hinner : ⟪R.1.cross P.1, uQ⟫ = Δ := by
      rw [inner_sub_right, inner_smul_right, real_inner_comm R.1 (R.1.cross P.1),
        EuclideanSpace.inner_self_cross, mul_zero, sub_zero, real_inner_comm,
        ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
        EuclideanSpace.tripleProd_cyclic]
    have h1 : ⟪e₂, uQ⟫ = (s / Real.sin a) * Δ := by
      simp only [he₂_def, he₁_def, EuclideanSpace.cross_smul_right, hcrP, smul_smul,
        inner_smul_left, RCLike.conj_to_real, hinner]; ring
    rw [h1, div_mul_eq_mul_div, mul_comm s Δ, mul_comm Δ s, hs_mul_Δ,
      show |Δ| = Real.sin a * Real.sin b * Real.sin γ from
        abs_tripleProd_eq_sin_mul_sin_mul_sin_sphericalAngle hli]; field_simp
  have huQ_eq : uQ = (Real.sin b * Real.cos γ) • e₁ + (Real.sin b * Real.sin γ) • e₂ := by
    have h := onb_decomp_fin3 (norm_coe_s2 R) he₁ he₂ hRe₁ hRe₂ he₁₂ uQ
    rwa [show ⟪R.1, uQ⟫ = 0 by simp [uQ, inner_sub_right, inner_smul_right],
      zero_smul, zero_add, he₁_uQ, he₂_uQ] at h
  have hnRP_e₂ : sphericalTriangleNormal Q.1 P.1 R.1 = (|Δ| * Real.sin a) • e₂ := by
    rw [sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      tripleProd_swap_first, EuclideanSpace.cross_anticomm, ← hcrP, huP_eq,
      EuclideanSpace.cross_smul_right, hRcross_e₁, smul_neg, neg_smul, neg_neg, smul_smul,
      smul_smul]; congr 1; rw [← hs_mul_Δ]; ring
  have hnRQ_e : sphericalTriangleNormal P.1 Q.1 R.1 =
      (|Δ| * Real.sin b) • (Real.sin γ • e₁ - Real.cos γ • e₂) := by
    have hcr1 : Q.1.cross R.1 = -(R.1.cross uQ) := by rw [EuclideanSpace.cross_anticomm]; simp [uQ,
      hcross_sub, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self]
    rw [sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      hcr1, huQ_eq, EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, hRcross_e₁, hRcross_e₂, show Δ • -((Real.sin b *
        Real.cos γ) • (s • e₂) + (Real.sin b * Real.sin γ) • ((-s) • e₁)) =
        ((s * Δ) * Real.sin b) • (Real.sin γ • e₁ - Real.cos γ • e₂) by module, hs_mul_Δ]
  let gRot : ℝ → E3 ≃ₗᵢ[ℝ] E3 := fun δ ↦ axisRotIso R.1 (norm_coe_s2 R) (-s * δ)
  let Q'f : ℝ → S2 := fun δ ↦ (gRot δ).sphereEquiv 1 Q
  have haxis0 {v : E3} (hv : ⟪R.1, v⟫ = 0) (θ : ℝ) : axisRotIso R.1 (norm_coe_s2 R) θ v =
      Real.cos θ • v + Real.sin θ • R.1.cross v := by
    simp [axisRotIso_apply, axisRot_def, hv, cross3_def, EuclideanSpace.cross_def]
  have hRfix (δ : ℝ) : gRot δ R.1 = R.1 := by rw [axisRotIso_apply, axisRot_self (norm_coe_s2 R)]
  have hcos_s (δ : ℝ) : Real.cos (-s * δ) = Real.cos δ := by simp only [s]; split_ifs <;> simp
  have hsin_s (δ : ℝ) : Real.sin (-s * δ) * s = -Real.sin δ := by simp only [s]; split_ifs <;> simp
  have hgRot_e₁ (δ : ℝ) : gRot δ e₁ = Real.cos δ • e₁ - Real.sin δ • e₂ := by
    simp only [gRot, haxis0 hRe₁, hRcross_e₁, smul_smul, hcos_s, hsin_s, neg_smul, sub_eq_add_neg]
  have hgRot_e₂ (δ : ℝ) : gRot δ e₂ = Real.sin δ • e₁ + Real.cos δ • e₂ := by
    simp only [gRot, haxis0 hRe₂, hRcross_e₂, smul_smul, hcos_s, mul_neg, hsin_s, neg_neg, add_comm]
  have hgRot_symm_e₂ (δ : ℝ) : (gRot δ).symm e₂ = (-Real.sin δ) • e₁ + Real.cos δ • e₂ := by
    rw [show (gRot δ).symm = gRot (-δ) by simp [gRot, axisRotIso_symm, mul_neg], hgRot_e₂]
    simp [Real.sin_neg, Real.cos_neg]
  have hgRot_uQ (δ : ℝ) : gRot δ uQ =
      (Real.sin b * Real.cos (γ - δ)) • e₁ + (Real.sin b * Real.sin (γ - δ)) • e₂ := by
    conv_lhs => rw [huQ_eq]
    rw [map_add, map_smul, map_smul, hgRot_e₁, hgRot_e₂, Real.cos_sub, Real.sin_sub]; module
  have hQ'_proj (δ : ℝ) : (Q'f δ).1 - ⟪R.1, (Q'f δ).1⟫ • R.1 = gRot δ uQ := by
    rw [show ⟪R.1, (Q'f δ).1⟫ = ⟪R.1, Q.1⟫ by
        simpa [Q'f, hRfix δ] using (gRot δ).inner_map_map R.1 Q.1,
      show (Q'f δ).1 = gRot δ Q.1 from LinearIsometryEquiv.coe_sphereEquiv_apply (gRot δ) 1 Q,
      show uQ = Q.1 - ⟪R.1, Q.1⟫ • R.1 from rfl, map_sub, map_smul, hRfix δ]
  have hQ'_triple (δ : ℝ) : EuclideanSpace.tripleProd P.1 (Q'f δ).1 R.1 =
      s * (Real.sin a * Real.sin b * Real.sin (γ - δ)) := by
    rw [show EuclideanSpace.tripleProd P.1 (Q'f δ).1 R.1 = ⟪R.1.cross uP, gRot δ uQ⟫ by
        rw [hcrP, ← hQ'_proj, inner_sub_right, inner_smul_right,
          real_inner_comm R.1 (R.1.cross P.1), EuclideanSpace.inner_self_cross, mul_zero,
          sub_zero, real_inner_comm, ← EuclideanSpace.tripleProd_def,
          EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_cyclic],
      huP_eq, EuclideanSpace.cross_smul_right, hRcross_e₁, smul_smul, hgRot_uQ]
    simp [inner_add_right, inner_smul_left, inner_smul_right, real_inner_comm e₁ e₂, he₁₂, he₂]
    ring
  have hQ'_angle_b (δ : ℝ) : InnerProductGeometry.angle R.1 (Q'f δ).1 = b := by
    have h := congrArg Real.arccos (show Real.cos (angle R.1 (Q'f δ).1) = Real.cos b by
      rw [← inner_eq_cos_angle_s2 R (Q'f δ), ← inner_eq_cos_angle_s2 R Q,
        LinearIsometryEquiv.coe_sphereEquiv_apply]
      simpa [hRfix δ] using (gRot δ).inner_map_map R.1 Q.1)
    rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
      Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)] at h
  have hQ'_sphericalAngle (δ : ℝ) (_ : 0 < δ) (hδγ : δ < γ) :
      sphericalAngle P R (Q'f δ) = γ - δ := by
    rw [sphericalAngle_def, hQ'_proj]; change angle uP (gRot δ uQ) = γ - δ
    have h := congrArg Real.arccos (show Real.cos (angle uP (gRot δ uQ)) = Real.cos (γ - δ) by
      rw [InnerProductGeometry.cos_angle, hnuP, show ‖gRot δ uQ‖ = Real.sin b by
        rw [(gRot δ).norm_map, hnuQ], huP_eq, hgRot_uQ]
      simp [inner_add_right, inner_smul_left, inner_smul_right, he₁, he₁₂]; field_simp)
    rwa [Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _),
      Real.arccos_cos (by linarith) (by linarith [hγ_mem.2])] at h
  have hQ'_li (δ : ℝ) (_ : 0 < δ) (hδγ : δ < γ) : LinearIndependent ℝ ![P.1, (Q'f δ).1, R.1] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent, hQ'_triple]
    have hsin_gd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hδγ) (by linarith [hγ_mem.2])
    exact mul_ne_zero (fun h ↦ by rw [h] at hs_sq; norm_num at hs_sq) (by positivity)
  have hcos_lt := (inner_slerp_half_gt_iff_cos_sphericalAngle_lt hli).mp hgt
  have hrot_cont (v : E3) : Continuous (fun δ : ℝ ↦ gRot δ v) := by
    rw [show (fun δ : ℝ ↦ gRot δ v) = fun δ ↦ Real.cos (-s * δ) • v + Real.sin (-s * δ) •
        cross3 R.1 v + ((1 - Real.cos (-s * δ)) * ⟪R.1, v⟫) • R.1 from
      funext fun δ ↦ by simp [gRot, axisRotIso_apply, axisRot_def]]; fun_prop
  have hQ'_cont_val : Continuous (fun δ : ℝ ↦ (Q'f δ).1) := by
    simpa [Q'f, LinearIsometryEquiv.coe_sphereEquiv_apply] using hrot_cont Q.1
  have hQ'f0 : Q'f 0 = Q := Subtype.ext (by simp [Q'f, gRot, axisRotIso_zero])
  have hE_cont : ContinuousAt (fun δ : ℝ ↦ sphericalTriangleExcess P (Q'f δ) R) 0 :=
    (continuousAt_sphericalTriangleExcess hli).comp_of_eq (((continuous_const (y := P)).prodMk
      ((hQ'_cont_val.subtype_mk _).prodMk (continuous_const (y := R)))).continuousAt (x := 0))
      (by simp [hQ'f0])
  let n'f : ℝ → E3 := fun δ ↦ sphericalTriangleNormal R.1 P.1 (Q'f δ).1
  let fP : ℝ → ℝ := fun δ ↦ ⟪R.1, n'f δ⟫ * ⟪Q.1, v_P⟫ - ⟪R.1, v_P⟫ * ⟪Q.1, n'f δ⟫
  let fQ : ℝ → ℝ := fun δ ↦ ⟪R.1, n'f δ⟫ * ⟪P.1, v_Q⟫ - ⟪R.1, v_Q⟫ * ⟪gRot δ P.1, n'f δ⟫
  have hn'f_cont : Continuous n'f := by
    have hcr := continuous_cross_const_left P.1 hQ'_cont_val
    rw [show n'f = fun δ ↦ ⟪R.1, P.1.cross (Q'f δ).1⟫ • P.1.cross (Q'f δ).1 from funext fun δ ↦
      by dsimp only [n'f]; rw [sphericalTriangleNormal_def, ← EuclideanSpace.cross_def]]
    exact (Continuous.inner (𝕜 := ℝ) continuous_const hcr).smul hcr
  have hn'0 : n'f 0 = sphericalTriangleNormal R.1 P.1 Q.1 := by simp [n'f, Q'f, gRot]
  have hR0 : ⟪R.1, n'f 0⟫ = Δ ^ 2 := by
    rw [hn'0, inner_sphericalTriangleNormal_self, EuclideanSpace.tripleProd_cyclic]
  have hfP_pos : 0 < fP 0 := by
    have hQ0 : ⟪Q.1, n'f 0⟫ = 0 := hn'0 ▸ inner_sphericalTriangleNormal_right _ _ _
    simp only [fP, hQ0, hR0, mul_zero, sub_zero]; exact mul_pos (sq_pos_of_ne_zero hΔ_ne) hvP_Q
  have hfQ_pos : 0 < fQ 0 := by
    have hP0 : ⟪gRot 0 P.1, n'f 0⟫ = 0 := by
      rw [show gRot 0 P.1 = P.1 by simp [gRot, axisRotIso_zero], hn'0]
      exact inner_sphericalTriangleNormal_left _ _ _
    simp only [fQ, hP0, hR0, mul_zero, sub_zero]; exact mul_pos (sq_pos_of_ne_zero hΔ_ne) hvQ_P
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
    ((((show ContinuousAt (fun δ : ℝ ↦ Real.cos (γ - δ)) 0 by fun_prop).eventually
        (Iio_mem_nhds (by simpa using hcos_lt))).and (hE_cont.eventually (Iio_mem_nhds
        (show sphericalTriangleExcess P (Q'f 0) R < sphericalTriangleExcess P Q R + ε by
          rw [hQ'f0]; linarith)))).and
     ((((Continuous.inner continuous_const hn'f_cont).mul continuous_const).sub
        (continuous_const.mul (Continuous.inner continuous_const hn'f_cont))).continuousAt
        |>.eventually (Ioi_mem_nhds hfP_pos) |>.and
      ((((Continuous.inner continuous_const hn'f_cont).mul continuous_const).sub
        (continuous_const.mul ((hrot_cont P.1).inner hn'f_cont))).continuousAt.eventually
          (Ioi_mem_nhds hfQ_pos))))
  set δ : ℝ := min γ δ₀ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hγ_mem.1 hδ₀_pos)
  obtain ⟨hδ_lt_γ, hδ_lt_0⟩ := lt_min_iff.mp (show δ < min γ δ₀ from
    half_lt_self (lt_min hγ_mem.1 hδ₀_pos))
  obtain ⟨⟨h1_δ, h2_δ⟩, hfP_δ, hfQ_δ⟩ :=
    @hδ₀ δ (by simpa [Real.dist_eq, abs_of_pos hδ_pos] using hδ_lt_0)
  have hli' := hQ'_li δ hδ_pos hδ_lt_γ; set Δ' := EuclideanSpace.tripleProd P.1 (Q'f δ).1 R.1
  have hΔ'_ne : Δ' ≠ 0 := EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli'
  have hc_pos : 0 < Δ / Δ' := by
    have hsin_gd := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hδ_lt_γ) (by linarith [hγ_mem.2])
    have hprod_pos : 0 < Δ * Δ' := by
      rw [show Δ' = _ from hQ'_triple δ, ← mul_assoc, mul_comm Δ s, hs_mul_Δ]
      exact mul_pos (abs_pos.mpr hΔ_ne) (by positivity)
    rw [show Δ / Δ' = (Δ * Δ') / Δ' ^ 2 by field_simp]
    exact div_pos hprod_pos (sq_pos_of_ne_zero hΔ'_ne)
  have hE_lt : sphericalTriangleExcess P Q R < sphericalTriangleExcess P (Q'f δ) R :=
    sphericalTriangleExcess_gt_of_sphericalAngle_lt_of_cos_le hli' hli rfl (hQ'_angle_b δ)
      (by rw [hQ'_sphericalAngle δ hδ_pos hδ_lt_γ]; linarith)
      (by rw [hQ'_sphericalAngle δ hδ_pos hδ_lt_γ, hQ'_angle_b δ]; exact h1_δ.le)
  have hRu_pos : 0 < ⟪R.1, n'f δ⟫ := by simpa [n'f, inner_sphericalTriangleNormal_self,
    EuclideanSpace.tripleProd_cyclic] using sq_pos_of_ne_zero hΔ'_ne
  have hPR_open (x : S2) (hxv : 0 < ⟪x.1, v_P⟫)
      (hxm : ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ < 0) : 0 < ⟪x.1, n'f δ⟫ :=
    halfspace_open_of_perp hli hvP_P (inner_sphericalTriangleNormal_left _ _ _) hvP_Q hvP_R
      hRu_pos (by simp only [Pi.sub_apply, Pi.mul_apply] at hfP_δ; linarith) hxv hxm
  have hli_sw : LinearIndependent ℝ ![Q.1, P.1, R.1] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent,
      tripleProd_swap_first P.1 Q.1 R.1]; exact neg_ne_zero.mpr hΔ_ne
  have hRQ_open (x : S2) (hxv : 0 < ⟪x.1, v_Q⟫)
      (hxm : ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0) :
      0 < ⟪((gRot δ).sphereEquiv 1 x).1, n'f δ⟫ := by
    have hsymm (w : E3) : ⟪w, (gRot δ).symm (n'f δ)⟫ = ⟪gRot δ w, n'f δ⟫ := by
      simpa using ((gRot δ).inner_map_map w ((gRot δ).symm (n'f δ))).symm
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← hsymm x.1]
    have hQ_u : ⟪Q.1, (gRot δ).symm (n'f δ)⟫ = 0 := by
      rw [hsymm, ← LinearIsometryEquiv.coe_sphereEquiv_apply]
      exact inner_sphericalTriangleNormal_right _ _ _
    have hR_u : ⟪R.1, (gRot δ).symm (n'f δ)⟫ = ⟪R.1, n'f δ⟫ := by rw [hsymm, hRfix δ]
    exact halfspace_open_of_perp hli_sw hvQ_Q hQ_u hvQ_P hvQ_R (hR_u ▸ hRu_pos)
      (by simp only [Pi.sub_apply, Pi.mul_apply] at hfQ_δ; rw [hR_u, hsymm]; linarith) hxv hxm
  have hsep (x : S2) (hxH : 0 < ⟪x.1, n_H⟫)
      (hxQ : ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ < 0) :
      0 < ⟪((gRot δ).sphereEquiv 1 x).1, sphericalTriangleNormal Q.1 P.1 R.1⟫ := by
    rw [show ⟪((gRot δ).sphereEquiv 1 x).1, sphericalTriangleNormal Q.1 P.1 R.1⟫ =
        ⟪x.1, (gRot δ).symm (sphericalTriangleNormal Q.1 P.1 R.1)⟫ by
      simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using
        (gRot δ).inner_map_map x.1 ((gRot δ).symm (sphericalTriangleNormal Q.1 P.1 R.1))]
    refine sep_halfspace_rotation hγ_mem.1 hγ_mem.2 hδ_pos hδ_lt_γ
      (mul_pos (abs_pos.mpr hΔ_ne) hsin_a) (mul_pos (abs_pos.mpr hΔ_ne) hsin_b)
      (by have h := onb_decomp_fin3 (norm_coe_s2 R) he₁ he₂ hRe₁ hRe₂ he₁₂ n_H
          rwa [hnH_R, zero_smul, zero_add] at h)
      (by have h1 : ⟪uP, n_H⟫ = ⟪P.1, n_H⟫ := by simp [uP, inner_sub_left, inner_smul_left, hnH_R]
          rw [huP_eq, inner_smul_left, RCLike.conj_to_real] at h1
          nlinarith only [h1, hnH_P, hsin_a])
      (by have h1 : ⟪uQ, n_H⟫ = ⟪Q.1, n_H⟫ := by simp [uQ, inner_sub_left, inner_smul_left, hnH_R]
          rw [huQ_eq, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
            RCLike.conj_to_real] at h1; nlinarith only [h1, hnH_Q, hsin_b])
      hnRQ_e (by rw [hnRP_e₂, map_smul, hgRot_symm_e₂]) hxH hxQ
  refine ⟨gRot δ, Subtype.ext (by rw [LinearIsometryEquiv.coe_sphereEquiv_apply]; exact hRfix δ),
    hli', hE_lt, by linarith, ⟨Δ / Δ', hc_pos, ?_⟩, ⟨Δ / Δ', hc_pos, ?_⟩,
    hPR_open, hRQ_open, hsep⟩
  · rw [sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      smul_smul]; congr 1
    rw [tripleProd_swap_first P.1 Q.1 R.1, tripleProd_swap_first P.1 (Q'f δ).1 R.1,
      show EuclideanSpace.tripleProd P.1 Q.1 R.1 = Δ from rfl,
      show EuclideanSpace.tripleProd P.1 (Q'f δ).1 R.1 = Δ' from rfl]; field_simp
  · rw [sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      sphericalTriangleNormal_def, ← EuclideanSpace.cross_def, ← EuclideanSpace.tripleProd_def,
      map_smul, show gRot δ (Q.1.cross R.1) = (gRot δ Q.1).cross (gRot δ R.1) by
        simpa [gRot, axisRotIso_apply, cross3_def, EuclideanSpace.cross_def] using
          axisRot_cross3 (norm_coe_s2 R) (-s * δ) Q.1 R.1,
      hRfix δ, smul_smul, ← LinearIsometryEquiv.coe_sphereEquiv_apply (gRot δ) 1 Q,
      show EuclideanSpace.tripleProd P.1 Q.1 R.1 = Δ from rfl,
      show EuclideanSpace.tripleProd P.1 (Q'f δ).1 R.1 = Δ' from rfl, div_mul_cancel₀ _ hΔ'_ne]

/-- A reflection-symmetric open spherically convex isoperimetric extremal domain `D ⊆ S²` with
area `< 2π` cannot have a frontier point `R` on one side of its symmetry great circle strictly
closer to the symmetry-chord midpoint `Metric.slerp P Q (1 / 2)` than the chord endpoint `P`. -/
theorem inner_le_of_symmetric_isoperimetric_eq
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      D).toReal < 2 * Real.pi)
    {L : ℝ} (hL : 0 < L) {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Set.Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi *
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ^ 2)
    {n_G : EuclideanSpace ℝ (Fin 3)} (hnG : ‖n_G‖ = 1)
    (hsym : (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1 '' D = D)
    {O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫_ℝ = 0)
    {P Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP_fr : P ∈ frontier D) (hQ_fr : Q ∈ frontier D)
    (hPnG : ⟪P.1, n_G⟫_ℝ = 0) (hQnG : ⟪Q.1, n_G⟫_ℝ = 0) (hPQ : P ≠ Q) (hPQn : P ≠ -Q)
    (hfr_G : frontier D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0} = {P, Q})
    {R : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hR_fr : R ∈ frontier D) (hRnG : 0 < ⟪R.1, n_G⟫_ℝ) :
    ⟪(Metric.slerp P Q (1 / 2) : EuclideanSpace ℝ (Fin 3)), R.1⟫_ℝ ≤
      ⟪(Metric.slerp P Q (1 / 2) : EuclideanSpace ℝ (Fin 3)), P.1⟫_ℝ := by
  by_contra hgt; push Not at hgt
  change (σ D).toReal < 2 * Real.pi at hA
  change L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2 at heq
  have hnG_ne : n_G ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnG; norm_num at hnG
  have hli := linearIndependent_chord_and_hemisphere hPnG hQnG hRnG hPQ hPQn
  have hΔ_pos := tripleProd_sq_pos hli
  have hpos_ne : (D ∩ Metric.openHemisphere n_G).Nonempty := by
    obtain ⟨x, hxH, hxD⟩ := mem_closure_iff.mp hR_fr.1 (Metric.openHemisphere n_G)
      (isOpen_openHemisphere _) (mem_openHemisphere.mpr hRnG); exact ⟨x, hxD, hxH⟩
  obtain ⟨hvP_P, _, hvP_Q, hvP_D, hvP_cl⟩ :=
    symmetric_supporting_tangent hopen hcl hconv hDint hnG hsym hpos_ne hP_fr hQ_fr hPnG hQnG hPQ
  obtain ⟨hvQ_Q, _, hvQ_P, hvQ_D, hvQ_cl⟩ := symmetric_supporting_tangent hopen hcl hconv hDint
    hnG hsym hpos_ne hQ_fr hP_fr hQnG hPnG hPQ.symm
  obtain ⟨n_H, _, hnH_R, hnH_D, hnH_cl⟩ :=
    exists_supporting_normal_of_convex_radialCone hopen ⟨O, hOD⟩ hcl hconv hDint hR_fr
  set A : ℝ := (σ D).toReal; set ε : ℝ := (2 * Real.pi - A) / 2
  obtain ⟨g, hgR, hli', hE_lt, hE_diff, ⟨cRP, hcRP_pos, hcRP_eq⟩, ⟨cRQ, hcRQ_pos, hcRQ_eq⟩,
    hPR_open, hRQ_open, hsep⟩ := exists_hinge_rotation hli hgt hvP_P hvP_Q (hvP_cl R hR_fr.1)
    hvQ_Q hvQ_P (hvQ_cl R hR_fr.1) hnH_R (hnH_cl P hP_fr.1) (hnH_cl Q hQ_fr.1)
    (show 0 < ε by dsimp only [ε]; linarith)
  set Q' : S2 := g.sphereEquiv 1 Q
  have hT_sub_D : sphericalTriangle P Q R ⊆ D := by
    rw [hDint]; refine interior_maximal (fun x hx ↦ ?_) (isOpen_sphericalTriangle P Q R)
    obtain ⟨h1, h2, h3⟩ := mem_sphericalTriangle_iff.mp hx; rw [sphericalTriangleNormal_swap] at h2
    exact mem_closure_of_pos_comb_three hconv hP_fr.1 hQ_fr.1 hR_fr.1 hΔ_pos h1.le h2.le h3.le
      (tripleProd_sq_smul_eq hli x.1)
  obtain ⟨hD₁_eq, hdisj_PR_RQ, hdisj_PR_T, hdisj_RQ_T, hD₁'_open, hD₁'_hemi,
    hdisj_PR_gRQ, hdisj_PR_T', hdisj_gRQ_T'⟩ :=
    hinge_upper_half_props hopen hli hPnG hQnG hRnG hvP_D hvQ_D hnH_R hnH_D (hnH_cl P hP_fr.1)
      (hnH_cl Q hQ_fr.1) hT_sub_D hgR hli' hcRP_pos hcRP_eq hcRQ_pos hcRQ_eq hPR_open hRQ_open hsep
  set D₁ : Set S2 := D ∩ Metric.openHemisphere n_G
  set E_PR : Set S2 := D₁ ∩ {x : S2 | ⟪x.1, sphericalTriangleNormal Q.1 P.1 R.1⟫ ≤ 0}
  set E_RQ : Set S2 := D₁ ∩ {x : S2 | ⟪x.1, sphericalTriangleNormal P.1 Q.1 R.1⟫ ≤ 0}
  set D₁' : Set S2 := E_PR ∪ sphericalTriangle P Q' R ∪ (g.sphereEquiv 1 '' E_RQ)
  obtain ⟨hD'_open, hτ'_D', hD'_area_two⟩ :=
    hinge_doubled_open_and_area hli' hD₁'_open hD₁'_hemi (fun z hz ↦ Or.inl (Or.inr hz))
  have hD₁_img : (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1 '' D₁ =
      D ∩ Metric.openHemisphere (-n_G) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hyD, hyH⟩, rfl⟩
      exact ⟨hsym ▸ mem_image_of_mem _ hyD, mem_openHemisphere.mpr (by
        rw [inner_neg_right, LinearIsometryEquiv.coe_sphereEquiv_apply,
          inner_refl_self_left hnG, neg_neg]; exact mem_openHemisphere.mp hyH)⟩
    · rintro ⟨hxD, hxH⟩
      refine ⟨(Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1 x,
        ⟨hsym ▸ mem_image_of_mem _ hxD, ?_⟩, refl_sphereEquiv_involutive n_G x⟩
      rw [mem_openHemisphere, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hnG]
      have := mem_openHemisphere.mp hxH; rwa [inner_neg_right] at this
  have hD₁_eq_neg : σ (D ∩ Metric.openHemisphere (-n_G)) = σ D₁ :=
    hD₁_img ▸ toSphere_volume_image_sphereEquiv _ D₁
  have hD₁_area : (σ D₁).toReal = A / 2 := by
    have h := σ_split_hemispheres_toReal hopen.measurableSet hnG_ne; rw [hD₁_eq_neg] at h; linarith
  have hE_RQ_meas : MeasurableSet E_RQ :=
    (hopen.inter (isOpen_openHemisphere _)).measurableSet.inter
      (isClosed_le (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have htri_vol {a b c : S2} (h : LinearIndependent ℝ ![a.1, b.1, c.1]) :
      (σ (sphericalTriangle a b c)).toReal = sphericalTriangleExcess a b c := by
    rw [σ, toSphere_volume_sphericalTriangle h,
      ENNReal.toReal_ofReal (sphericalTriangleExcess_pos h).le]
  have htoR3 (s₁ s₂ s₃ : Set S2) :
      (σ s₁ + σ s₂ + σ s₃).toReal = (σ s₁).toReal + (σ s₂).toReal + (σ s₃).toReal := by
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨σ_ne_top _, σ_ne_top _⟩) (σ_ne_top _),
      ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)]
  have hD₁_sum :
      (σ D₁).toReal = (σ E_PR).toReal + sphericalTriangleExcess P Q R + (σ E_RQ).toReal := by
    have h1 : σ D₁ = σ E_PR + σ (sphericalTriangle P Q R) + σ E_RQ := by
      rw [hD₁_eq, measure_union (Disjoint.union_left hdisj_PR_RQ hdisj_RQ_T.symm) hE_RQ_meas,
        measure_union hdisj_PR_T (isOpen_sphericalTriangle P Q R).measurableSet]
    rw [h1, htoR3, htri_vol hli]
  have hgRQ_meas : MeasurableSet (g.sphereEquiv 1 '' E_RQ) := sphereEquiv_eq_homeo g ▸
    (g.sphereHomeomorph 1).measurableEmbedding.measurableSet_image.mpr hE_RQ_meas
  have hD₁'_area : (σ D₁').toReal =
      A / 2 + (sphericalTriangleExcess P Q' R - sphericalTriangleExcess P Q R) := by
    have h1 : σ D₁' = σ E_PR + σ (sphericalTriangle P Q' R) + σ (g.sphereEquiv 1 '' E_RQ) := by
      rw [measure_union (Disjoint.union_left hdisj_PR_gRQ hdisj_gRQ_T'.symm) hgRQ_meas,
        measure_union hdisj_PR_T' (isOpen_sphericalTriangle P Q' R).measurableSet]
    have hg_vol : σ (g.sphereEquiv 1 '' E_RQ) = σ E_RQ := toSphere_volume_image_sphereEquiv g E_RQ
    rw [h1, htoR3, htri_vol hli', hg_vol]; linarith
  set D' : Set S2 :=
    D₁' ∪ (slerp P Q' '' Ioo (0 : ℝ) 1) ∪ (reflOn (sphericalTriangleNormal R.1 P.1 Q'.1) '' D₁')
  obtain ⟨_, ⟨hQR_ne, hQR_neg⟩, ⟨hRP_ne, hRP_neg⟩⟩ := ne_and_ne_neg_of_li3_s2 hli
  obtain ⟨_, ⟨_, hQ'R_neg⟩, _⟩ := ne_and_ne_neg_of_li3_s2 hli'
  have hPR_neg : P ≠ -R := fun h ↦ hRP_neg (neg_eq_iff_eq_neg.mp h.symm)
  obtain ⟨η₂, hη₂0, hη₂mid, hη₂L, hη₂_inj, hη₂_lip, hη₂_fr, _, hneg₂, hcov_pos, _⟩ :=
    exists_oriented_bisecting_frontier_arc hopen hcl hconv hDint hL hclosed hinj hlip hfr hnG
      hOD hOnG hD₁_area (hD₁_eq_neg ▸ hD₁_area) hpos_ne (hD₁_img ▸ hpos_ne.image _) heq
      hP_fr hQ_fr hPnG hQnG hPQ hfr_G
  obtain ⟨s_R, hs_R_Ioo, hη₂R⟩ : R ∈ η₂ '' Ioo 0 (L / 2) := hcov_pos ▸
    (⟨hR_fr, mem_openHemisphere.mpr hRnG⟩ : R ∈ frontier D ∩ Metric.openHemisphere n_G)
  have hη₂_half_inj : Set.InjOn η₂ (Icc 0 (L / 2)) :=
    hη₂_inj.mono (Icc_subset_Ico_right (half_lt_self hL))
  have hη₂_half_lip (s : ℝ) (hs : s ∈ Icc 0 (L / 2)) (t : ℝ) (ht : t ∈ Icc 0 (L / 2)) :
      sphericalDist (η₂ s) (η₂ t) ≤ |s - t| :=
    hη₂_lip s ⟨hs.1, by linarith [hs.2]⟩ t ⟨ht.1, by linarith [ht.2]⟩
  have hη₂_half_img : η₂ '' Icc 0 (L / 2) ⊆ frontier D :=
    fun _ ⟨s, hs, hEq⟩ ↦ hη₂_fr ▸ ⟨s, ⟨hs.1, by linarith [hs.2]⟩, hEq⟩
  have hη₂_half_cov (y : S2) (hy : y ∈ frontier D) (_ : 0 ≤ ⟪y.1, n_G⟫) :
      y ∈ η₂ '' Icc 0 (L / 2) := by
    obtain ⟨u, hu, rfl⟩ := hη₂_fr ▸ hy
    rcases le_or_gt u (L / 2) with hle | hgt; · exact ⟨u, ⟨hu.1, hle⟩, rfl⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    exacts [⟨0, ⟨le_rfl, by linarith⟩, hη₂0.trans hη₂L.symm⟩,
      False.elim (by linarith [hneg₂ u ⟨hgt, hlt⟩])]
  have hrefl_id (x : S2) : (LinearIsometryEquiv.refl ℝ E3).sphereEquiv 1 x = x :=
    Subtype.ext (LinearIsometryEquiv.coe_sphereEquiv_apply _ 1 x)
  obtain ⟨L₁, α₁, hL₁_pos, hL₁_le, hα₁0', hα₁L₁, hα₁_lip, hα₁_cl', hα₁_sl'⟩ :=
    ear_curve_of_arc (D' := D') hopen hcl hconv hDint hs_R_Ioo hnG_ne hOD hOnG hP_fr hR_fr hPnG
      hRnG hPQ hPQn hRP_ne.symm hPR_neg hfr_G hli hT_sub_D hη₂0 hη₂mid hη₂R hη₂_half_inj
      hη₂_half_lip hη₂_half_img hη₂_half_cov (LinearIsometryEquiv.refl ℝ E3) (hrefl_id R)
      (by rintro _ ⟨x, hx, rfl⟩; rw [hrefl_id]; exact Or.inl (Or.inl (Or.inl (Or.inl hx))))
  have hli_sw : LinearIndependent ℝ ![Q.1, P.1, R.1] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent,
      tripleProd_swap_first P.1 Q.1 R.1]
    exact neg_ne_zero.mpr (EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent.mpr hli)
  obtain ⟨L₂, α₂', hL₂_pos, hL₂_le, hα₂'0, hα₂'L₂, hα₂'_lip, hα₂'_cl, hα₂'_sl⟩ :=
    ear_curve_of_arc (D' := D') hopen hcl hconv hDint (show L / 2 - s_R ∈ Ioo 0 (L / 2) from
        ⟨sub_pos.mpr hs_R_Ioo.2, by linarith [hs_R_Ioo.1]⟩)
      hnG_ne hOD hOnG hQ_fr hR_fr hQnG hRnG hPQ.symm (fun h ↦ hPQn (by rw [h, neg_neg])) hQR_ne
      hQR_neg (hfr_G.trans (pair_comm P Q)) hli_sw
      (by rw [sphericalTriangle_cycle, sphericalTriangle_swap]; exact hT_sub_D)
      (α := fun t ↦ η₂ (L / 2 - t)) (by rw [sub_zero, hη₂mid]) (by rw [sub_self, hη₂0])
      (by rw [sub_sub_cancel, hη₂R]) (fun s hs t ht hEq ↦ by
        have := hη₂_half_inj ⟨by linarith [hs.2], by linarith [hs.1]⟩
          ⟨by linarith [ht.2], by linarith [ht.1]⟩ hEq; linarith)
      (lipschitz_rev hη₂_half_lip) (fun _ ⟨s, hs, hEq⟩ ↦
        hη₂_half_img ⟨L / 2 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hEq⟩)
      (fun y hy hy_nn ↦ by obtain ⟨u, hu, rfl⟩ := hη₂_half_cov y hy hy_nn
                           exact ⟨L / 2 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
                             by dsimp only; rw [sub_sub_cancel]⟩)
      g hgR (fun _ ⟨x, hx, hEq⟩ ↦ Or.inl (Or.inl (Or.inr ⟨x, hx, hEq⟩)))
  let α₂ : ℝ → S2 := fun t ↦ α₂' (L₂ - t)
  have hα₂_img : α₂ '' Icc 0 L₂ = α₂' '' Icc 0 L₂ := by
    ext z; exact ⟨fun ⟨t, ht, hEq⟩ ↦ ⟨L₂ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hEq⟩,
      fun ⟨t, ht, hEq⟩ ↦ ⟨L₂ - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        by dsimp only [α₂]; rw [sub_sub_cancel, hEq]⟩⟩
  obtain ⟨γ, hγ0, hγ_lip, hγ_cov⟩ := hinge_frontier_covered hli' rfl rfl hD₁'_hemi
    hD'_open hτ'_D' hL₁_pos hL₂_pos (α₂ := α₂) (hα₁0'.trans (hrefl_id P)) hα₁L₁ hα₁_lip
    (fun y ⟨hycl, hyD'⟩ ↦ hα₁_cl' y ⟨⟨y, hycl, hrefl_id y⟩, hyD'⟩)
    (fun y hy hyD' ↦ hα₁_sl' y (by rwa [hrefl_id]) hyD')
    (show α₂ 0 = R by dsimp only [α₂]; rw [sub_zero, hα₂'L₂])
    (show α₂ L₂ = Q' by dsimp only [α₂]; rw [sub_self, hα₂'0]) (lipschitz_rev hα₂'_lip)
    (fun y hy ↦ hα₂_img ▸ hα₂'_cl y hy) (by
      rintro y ⟨lam, hlam, rfl⟩ hyD'; rw [hα₂_img]
      exact hα₂'_sl _ ⟨1 - lam, ⟨by linarith [hlam.2], by linarith [hlam.1]⟩,
        slerp_symm hQ'R_neg lam⟩ hyD')
  have hiso := spherical_isoperimetric_ineq_of_frontier_subset_lipschitz hD'_open
    (by linarith : 0 ≤ 2 * (L₁ + L₂)) hγ0 hγ_lip hγ_cov
  change 4 * Real.pi * (σ D').toReal - (σ D').toReal ^ 2 ≤ (2 * (L₁ + L₂)) ^ 2 at hiso
  rw [hD'_area_two, hD₁'_area] at hiso
  have hquad_lt : 4 * Real.pi * A - A ^ 2 < 4 * Real.pi * (2 * (A / 2 +
      (sphericalTriangleExcess P Q' R - sphericalTriangleExcess P Q R))) -
      (2 * (A / 2 + (sphericalTriangleExcess P Q' R - sphericalTriangleExcess P Q R))) ^ 2 := by
    dsimp only [ε] at hE_diff; nlinarith
  nlinarith [sq_le_sq' (by linarith) (show 2 * (L₁ + L₂) ≤ L by linarith)]

end PaperLib.InnerProductGeometry
