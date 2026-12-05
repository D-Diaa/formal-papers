module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import PaperLib.Geometry.Sphere.VoronoiComparison

import PaperLib.Geometry.Sphere.GnomonicConvexHull
import PaperLib.Geometry.Sphere.SphericalBrunnMinkowski
import PaperLib.Geometry.Sphere.SphericalConvexChord
import PaperLib.Geometry.Sphere.SphericalConvexSymmetry
import PaperLib.Geometry.Sphere.SphericalHingeRigidity
import PaperLib.Geometry.Sphere.Triangle

/-!
# Spherical Cap Rigidity for Isoperimetric Extremals on `S²`

Equality characterization for the spherical isoperimetric inequality on the unit `2`-sphere
`S² ⊆ EuclideanSpace ℝ (Fin 3)` under standard Lean axioms:

* `PaperLib.InnerProductGeometry.eq_openSphericalCap_of_isoperimetric_eq_lt_two_pi`: every open
  connected hemispherical domain `D ⊆ S²` with area `< 2π` whose frontier is traced by a simple
  closed `1`-Lipschitz curve of length `L` satisfying `L² = 4π σ(D) - σ(D)²` is an open spherical
  cap `Metric.openSphericalCap c t` (`t ∈ (0, 1)`) with frontier `{x ∈ S² | ⟪x, c⟫ = t}`.

The proof proceeds by three-stage reflection symmetrization built on
`SphericalConvexSymmetry` and the hinge-perturbation rigidity theorem of `SphericalHingeRigidity`:
1. Doubly-symmetric extremals are spherical caps centered at the intersection of their two
   orthogonal symmetry great circles.
2. Singly-symmetric extremals are doubled across an orthogonal area-bisecting great circle.
3. General convex extremals are doubled across an area-bisecting great circle through an interior
   point.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Part 1: Sphere, Reflection, Cap Uniqueness, and Convexity Utilities -/

private noncomputable def σ : Measure S2 := (volume : Measure E3).toSphere

private instance instIsFiniteMeasureσ : IsFiniteMeasure σ where
  measure_univ_lt_top := by
    change (volume : Measure E3).toSphere Set.univ < ⊤
    rw [toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top

private lemma σ_ne_top (s : Set S2) : σ s ≠ ⊤ := measure_ne_top σ s

private lemma norm_coe_s2 (x : S2) : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

private lemma inner_self_s2 (x : S2) : ⟪(x : E3), (x : E3)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_s2, one_pow]

private lemma sphereEquiv_eq_homeo (e : E3 ≃ₗᵢ[ℝ] E3) :
    (e.sphereEquiv 1 : S2 → S2) = e.sphereHomeomorph 1 := funext fun x ↦ Subtype.ext (by
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereHomeomorph_apply])

private lemma image_closure_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    e.sphereEquiv 1 '' closure s = closure (e.sphereEquiv 1 '' s) := by
  rw [sphereEquiv_eq_homeo, (e.sphereHomeomorph 1).image_closure]

private lemma image_frontier_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (s : Set S2) :
    e.sphereEquiv 1 '' frontier s = frontier (e.sphereEquiv 1 '' s) := by
  rw [sphereEquiv_eq_homeo, (e.sphereHomeomorph 1).image_frontier]

private lemma refl_apply_of_norm_eq_one {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    Submodule.reflection (ℝ ∙ n)ᗮ x = x - (2 * ⟪n, x⟫) • n := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ n) x
  have hsp : (ℝ ∙ n).starProjection x = ⟪n, x⟫ • n := by
    simp [Submodule.starProjection_singleton, hn]
  have horth : (ℝ ∙ n)ᗮ.starProjection x = x - ⟪n, x⟫ • n := eq_sub_of_add_eq' (hsp ▸ hsum)
  rw [Submodule.reflection_apply, horth]; module

private lemma refl_sphereEquiv_involutive (n : E3) (x : S2) :
    (Submodule.reflection (ℝ ∙ n)ᗮ).sphereEquiv 1
      ((Submodule.reflection (ℝ ∙ n)ᗮ).sphereEquiv 1 x) = x := Subtype.ext (by
  rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
  exact Submodule.reflection_reflection (ℝ ∙ n)ᗮ x.1)

private lemma inner_refl_self_left {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    ⟪Submodule.reflection (ℝ ∙ n)ᗮ x, n⟫ = -⟪x, n⟫ := by
  rw [refl_apply_of_norm_eq_one hn, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm x n]; ring

private lemma σ_split_hemispheres_toReal {s : Set S2} (hs : MeasurableSet s)
    {n : E3} (hn : n ≠ 0) :
    (σ (s ∩ openHemisphere n)).toReal + (σ (s ∩ openHemisphere (-n))).toReal = (σ s).toReal := by
  rw [← ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)]; congr 1
  let G : Set S2 := {x | ⟪x.1, n⟫ = 0}
  have hunion : s = (s ∩ openHemisphere n) ∪ (s ∩ openHemisphere (-n)) ∪ (s ∩ G) := by
    ext x
    simp only [G, mem_union, mem_inter_iff, mem_openHemisphere, inner_neg_right, mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, by rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx⟩
    rcases lt_trichotomy 0 ⟪x.1, n⟫ with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h.symm⟩
    · exact Or.inl (Or.inr ⟨hx, neg_pos.mpr h⟩)
  have hd1 : Disjoint (s ∩ openHemisphere n) (s ∩ openHemisphere (-n)) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      have h2' := mem_openHemisphere.mp h2.2; rw [inner_neg_right] at h2'
      linarith [mem_openHemisphere.mp h1.2]
  have hd2 : Disjoint ((s ∩ openHemisphere n) ∪ (s ∩ openHemisphere (-n))) (s ∩ G) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      have hg : ⟪x.1, n⟫ = 0 := h2.2
      rcases h1 with h1 | h1
      · linarith [mem_openHemisphere.mp h1.2]
      · have h1' := mem_openHemisphere.mp h1.2; rw [inner_neg_right] at h1'; linarith
  have hG0 : σ (s ∩ G) = 0 :=
    measure_mono_null inter_subset_right (toSphere_volume_greatCircle_eq_zero hn)
  have hGm : MeasurableSet (s ∩ G) := hs.inter
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  conv_rhs => rw [hunion]
  rw [measure_union hd2 hGm, hG0, add_zero,
    measure_union hd1 (hs.inter (isOpen_openHemisphere _).measurableSet)]

private lemma dist_le_sphericalDist_s2 (x y : S2) : dist x y ≤ sphericalDist x y := by
  have hsq : dist x y ^ 2 = 2 * (1 - Real.cos (sphericalDist x y)) := by
    rw [dist_sq_unitSphere_eq, cos_sphericalDist]
  have hsin_nn : 0 ≤ Real.sin (sphericalDist x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
    (by linarith [sphericalDist_nonneg x y]) (by linarith [sphericalDist_le_pi x y, Real.pi_pos])
  have h2 := Real.cos_two_mul (sphericalDist x y / 2)
  have hsin2 := Real.sin_sq_add_cos_sq (sphericalDist x y / 2)
  rw [show 2 * (sphericalDist x y / 2) = sphericalDist x y by ring] at h2
  have hsin : dist x y = 2 * Real.sin (sphericalDist x y / 2) := by
    nlinarith [dist_nonneg (x := x) (y := y)]
  rw [hsin]
  linarith [Real.sin_le (by linarith [sphericalDist_nonneg x y] : 0 ≤ sphericalDist x y / 2)]

private lemma continuousOn_of_sphericalDist_lip {a b : ℝ} {γ : ℝ → S2}
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, sphericalDist (γ s) (γ t) ≤ |s - t|) :
    ContinuousOn γ (Icc a b) :=
  (lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact (dist_le_sphericalDist_s2 (γ s) (γ t)).trans (hlip s hs t ht) :
    LipschitzOnWith 1 γ (Icc a b)).continuousOn

private lemma orthonormal_repr_fin3 {e₁ e₂ e₃ : E3} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1)
    (h3 : ‖e₃‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0) (x : E3) :
    x = ⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪e₃, x⟫ • e₃ := by
  let v : Fin 3 → E3 := ![e₁, e₂, e₃]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, h1, h2, h3, h12, h13, h23, real_inner_comm]
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hv.linearIndependent).trans
      ((Fintype.card_fin 3).trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm))
  set y : E3 := x - (⟪e₁, x⟫ • e₁ + ⟪e₂, x⟫ • e₂ + ⟪e₃, x⟫ • e₃)
  have hy_orth : y ∈ (Submodule.span ℝ (Set.range v))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun c _ _ h₁ ↦ by rw [real_inner_smul_left, h₁, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    fin_cases i <;>
      simp [y, v, inner_sub_right, inner_add_right, inner_smul_right,
        h1, h2, h3, h12, h13, h23, real_inner_comm]
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hy_orth
  exact sub_eq_zero.mp hy_orth

private lemma frontier_inter_open_eq {A B U : Set S2} (hU : IsOpen U) (heq : A ∩ U = B ∩ U) :
    frontier A ∩ U = frontier B ∩ U := by
  have hcl : ∀ {X Y : Set S2}, X ∩ U = Y ∩ U → closure X ∩ U ⊆ closure Y ∩ U :=
    fun hXY x ⟨hxcl, hxU⟩ ↦ ⟨mem_closure_iff.mpr fun V hV hxV ↦ by
      obtain ⟨y, hyVU, hyX⟩ := mem_closure_iff.mp hxcl (V ∩ U) (hV.inter hU) ⟨hxV, hxU⟩
      exact ⟨y, hyVU.1, ((Set.ext_iff.mp hXY y).mp ⟨hyX, hyVU.2⟩).1⟩, hxU⟩
  have hint : ∀ {X Y : Set S2}, X ∩ U = Y ∩ U → interior X ∩ U ⊆ interior Y ∩ U :=
    fun {X _} hXY x ⟨hxint, hxU⟩ ↦ ⟨mem_interior.mpr ⟨interior X ∩ U,
      fun y ⟨hy1, hy2⟩ ↦ ((Set.ext_iff.mp hXY y).mp ⟨interior_subset hy1, hy2⟩).1,
      isOpen_interior.inter hU, ⟨hxint, hxU⟩⟩, hxU⟩
  have hcl_eq : closure A ∩ U = closure B ∩ U := subset_antisymm (hcl heq) (hcl heq.symm)
  have hint_eq : interior A ∩ U = interior B ∩ U := subset_antisymm (hint heq) (hint heq.symm)
  ext x; constructor <;> rintro ⟨⟨hx1, hx2⟩, hxU⟩
  · exact ⟨⟨((Set.ext_iff.mp hcl_eq x).mp ⟨hx1, hxU⟩).1,
      fun h ↦ hx2 ((Set.ext_iff.mp hint_eq x).mpr ⟨h, hxU⟩).1⟩, hxU⟩
  · exact ⟨⟨((Set.ext_iff.mp hcl_eq x).mpr ⟨hx1, hxU⟩).1,
      fun h ↦ hx2 ((Set.ext_iff.mp hint_eq x).mp ⟨h, hxU⟩).1⟩, hxU⟩

private lemma pair_eq_of_mem_of_mem {a b x y : S2} (hxy : x ≠ y)
    (hx : x ∈ ({a, b} : Set S2)) (hy : y ∈ ({a, b} : Set S2)) : ({a, b} : Set S2) = {x, y} := by
  simp only [mem_insert_iff, mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact pair_comm _ _
  · exact absurd rfl hxy

private lemma exists_mem_openHemisphere_of_isOpen_mem_greatCircle {D : Set S2} (hopen : IsOpen D)
    {n : E3} (hn : ‖n‖ = 1) {O : S2} (hOD : O ∈ D) (hOn : ⟪O.1, n⟫ = 0) :
    (D ∩ Metric.openHemisphere n).Nonempty := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen O hOD
  set θ : ℝ := min (ε / 2) (Real.pi / 4)
  have hθ_pos : 0 < θ := lt_min (half_pos hε_pos) (by positivity)
  have hθ_le : θ ≤ ε / 2 := min_le_left _ _
  have hθ_lt_pi : θ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  let x : S2 := ⟨Real.cos θ • O.1 + Real.sin θ • n, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖Real.cos θ • O.1 + Real.sin θ • n‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_coe_s2,
        hn, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, hOn,
        mul_zero, mul_zero, mul_zero, add_zero]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (Real.cos θ • O.1 + Real.sin θ • n)])⟩
  have hx_dist : dist x O < ε := by
    have hsq : dist x O ^ 2 = 2 * (1 - Real.cos θ) := by
      rw [dist_sq_unitSphere_eq]
      have h1 : ⟪x.1, O.1⟫ = Real.cos θ := by
        have hnO : ⟪n, O.1⟫ = 0 := by rw [real_inner_comm, hOn]
        simp only [x, inner_add_left, real_inner_smul_left, inner_self_s2, mul_one, hnO, mul_zero,
          add_zero]
      rw [h1]
    have hsin : dist x O = 2 * Real.sin (θ / 2) := by
      have h2 := Real.cos_two_mul (θ / 2)
      have h3 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      have hnn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      nlinarith [dist_nonneg (x := x) (y := O)]
    rw [hsin]
    linarith [Real.sin_le (show 0 ≤ θ / 2 by linarith)]
  refine ⟨x, hball hx_dist, mem_openHemisphere.mpr ?_⟩
  simp only [x, inner_add_left, real_inner_smul_left, hOn, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
  exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])

private lemma toSphere_volume_openSphericalCap_lt_of_lt (c : S2) {t₁ t₂ : ℝ}
    (ht₁ : -1 < t₁) (hlt : t₁ < t₂) (ht₂ : t₂ < 1) :
    (σ (Metric.openSphericalCap (c : E3) t₂)).toReal <
      (σ (Metric.openSphericalCap (c : E3) t₁)).toReal := by
  set m : ℝ := (t₁ + t₂) / 2
  have hm_lt1 : m ^ 2 < 1 := by dsimp only [m]; nlinarith
  obtain ⟨e, he_norm, hce⟩ : ∃ e : E3, ‖e‖ = 1 ∧ ⟪c.1, e⟫ = 0 := by
    have hfin : Module.finrank ℝ (ℝ ∙ c.1)ᗮ ≠ 0 := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ c.1)
      have h2 : Module.finrank ℝ (ℝ ∙ c.1) = 1 :=
        finrank_span_singleton fun h0 ↦ by
          have := norm_coe_s2 c; rw [h0, norm_zero] at this; norm_num at this
      have h3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
      omega
    have hnb : (ℝ ∙ c.1)ᗮ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; exact hfin rfl
    obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    refine ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)], ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw_mem, mul_zero]
  set r : ℝ := Real.sqrt (1 - m ^ 2)
  let x₀ : S2 := ⟨m • c.1 + r • e, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖m • c.1 + r • e‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_coe_s2,
        he_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, hce,
        mul_zero, mul_zero, mul_zero, add_zero, Real.sq_sqrt (by linarith : 0 ≤ 1 - m ^ 2)]; ring
    nlinarith [norm_nonneg (m • c.1 + r • e)])⟩
  have hx₀_inner : ⟪x₀.1, c.1⟫ = m := by
    have hec : ⟪e, c.1⟫ = 0 := by rw [real_inner_comm, hce]
    simp only [x₀, inner_add_left, real_inner_smul_left, inner_self_s2, mul_one, hec, mul_zero,
      add_zero]
  let U : Set S2 := {x : S2 | t₁ < ⟪x.1, c.1⟫} ∩ {x : S2 | ⟪x.1, c.1⟫ < t₂}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).inter
      (isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const)
  have hU_ne : U.Nonempty := ⟨x₀,
    ⟨by change t₁ < ⟪x₀.1, c.1⟫; rw [hx₀_inner]; dsimp only [m]; linarith,
     by change ⟪x₀.1, c.1⟫ < t₂; rw [hx₀_inner]; dsimp only [m]; linarith⟩⟩
  have hU_pos : 0 < (σ U).toReal :=
    ENNReal.toReal_pos (toSphere_volume_pos_of_isOpen_nonempty hU_open hU_ne).ne' (σ_ne_top U)
  have hdisj : Disjoint (Metric.openSphericalCap (c : E3) t₂) U :=
    disjoint_left.mpr fun x hx1 hx2 ↦ by
      have hx2' : ⟪x.1, c.1⟫ < t₂ := hx2.2; linarith [mem_openSphericalCap.mp hx1]
  have hsub : Metric.openSphericalCap (c : E3) t₂ ∪ U ⊆ Metric.openSphericalCap (c : E3) t₁ := by
    rintro x (hx | hx)
    · exact mem_openSphericalCap.mpr (hlt.trans (mem_openSphericalCap.mp hx))
    · exact mem_openSphericalCap.mpr hx.1
  have hle : σ (Metric.openSphericalCap (c : E3) t₂) + σ U ≤
      σ (Metric.openSphericalCap (c : E3) t₁) := by
    rw [← measure_union hdisj hU_open.measurableSet]; exact measure_mono hsub
  have hreal := ENNReal.toReal_mono (σ_ne_top _) hle
  rw [ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)] at hreal; linarith

private lemma eq_of_toSphere_volume_openSphericalCap_eq {c₁ c₂ : S2} {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Ioo (-1 : ℝ) 1) (ht₂ : t₂ ∈ Ioo (-1 : ℝ) 1)
    (heq : (σ (Metric.openSphericalCap (c₁ : E3) t₁)).toReal =
      (σ (Metric.openSphericalCap (c₂ : E3) t₂)).toReal) : t₁ = t₂ := by
  obtain ⟨e, he⟩ := LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq
    (𝕜 := ℝ) c₂.2 c₁.2
  have himg : e.sphereEquiv 1 '' Metric.openSphericalCap (c₂ : E3) t₂ =
      Metric.openSphericalCap (c₁ : E3) t₂ := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [mem_openSphericalCap, LinearIsometryEquiv.coe_sphereEquiv_apply, ← he,
        LinearIsometryEquiv.inner_map_map]
      exact mem_openSphericalCap.mp hy
    · intro hx
      refine ⟨e.symm.sphereEquiv 1 x, ?_, Subtype.ext (by simp)⟩
      rw [mem_openSphericalCap, LinearIsometryEquiv.coe_sphereEquiv_apply,
        ← e.inner_map_map (e.symm x.1) c₂.1, e.apply_symm_apply, he]
      exact mem_openSphericalCap.mp hx
  have hvol2 : (σ (Metric.openSphericalCap (c₁ : E3) t₂)).toReal =
      (σ (Metric.openSphericalCap (c₂ : E3) t₂)).toReal := by
    rw [← himg]; change ((volume : Measure E3).toSphere _).toReal = _
    rw [toSphere_volume_image_sphereEquiv]; rfl
  rw [← hvol2] at heq
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact False.elim ((toSphere_volume_openSphericalCap_lt_of_lt c₁ ht₁.1 hlt ht₂.2).ne' heq)
  · rfl
  · exact False.elim ((toSphere_volume_openSphericalCap_lt_of_lt c₁ ht₂.1 hgt ht₁.2).ne heq)

private lemma eq_of_openSphericalCap_inter_eq {n : E3} {c₁ c₂ : S2} {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hc₁n : ⟪c₁.1, n⟫ = 0) (hc₂n : ⟪c₂.1, n⟫ = 0)
    (heq : Metric.openSphericalCap c₁.1 t ∩ {x : S2 | ⟪x.1, n⟫ = 0} =
      Metric.openSphericalCap c₂.1 t ∩ {x : S2 | ⟪x.1, n⟫ = 0}) : c₁ = c₂ := by
  by_contra hne
  by_cases hneg : c₁ = -c₂
  · have hc₁_in : c₁ ∈ Metric.openSphericalCap c₁.1 t ∩ {x : S2 | ⟪x.1, n⟫ = 0} :=
      ⟨mem_openSphericalCap.mpr (by rw [inner_self_s2]; exact ht.2), hc₁n⟩
    have hc₁_in2 : c₁ ∈ Metric.openSphericalCap c₂.1 t := (heq ▸ hc₁_in).1
    have hlt := mem_openSphericalCap.mp hc₁_in2
    rw [hneg, show ((-c₂ : S2) : E3) = -(c₂ : E3) from rfl, inner_neg_left, inner_self_s2] at hlt
    linarith [ht.1]
  have h12_lt : ⟪c₁.1, c₂.1⟫ < 1 := lt_of_le_of_ne (inner_unitSphere_mem_Icc c₁ c₂).2
    (mt (inner_unitSphere_eq_one_iff c₁ c₂).mp hne)
  have h12_gt : -1 < ⟪c₁.1, c₂.1⟫ := lt_of_le_of_ne (inner_unitSphere_mem_Icc c₁ c₂).1
    (Ne.symm (mt (inner_unitSphere_eq_neg_one_iff c₁ c₂).mp hneg))
  let v : E3 := c₂.1 - ⟪c₁.1, c₂.1⟫ • c₁.1
  have hv_sq : ‖v‖ ^ 2 = 1 - ⟪c₁.1, c₂.1⟫ ^ 2 := by
    dsimp only [v]
    rw [norm_sub_sq_real, norm_coe_s2, norm_smul, Real.norm_eq_abs, norm_coe_s2, mul_one,
      inner_smul_right, real_inner_comm c₂.1 c₁.1, sq_abs]; ring
  have hv_pos : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  let e : E3 := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hc₁e : ⟪c₁.1, e⟫ = 0 := by
    dsimp only [e, v]
    rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_s2, mul_one, sub_self,
      mul_zero]
  have hen : ⟪e, n⟫ = 0 := by
    dsimp only [e, v]
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hc₁n, hc₂n, mul_zero,
      sub_zero, mul_zero]
  have hc₂e : ⟪e, c₂.1⟫ = ‖v‖ := by
    dsimp only [e]
    rw [real_inner_smul_left]
    have h1 : ⟪v, c₂.1⟫ = ‖v‖ ^ 2 := by
      dsimp only [v]
      rw [inner_sub_left, real_inner_smul_left, inner_self_s2, hv_sq]; ring
    rw [h1]; field_simp [hv_pos.ne']
  let γ : ℝ → S2 := fun θ ↦ ⟨Real.cos θ • c₁.1 - Real.sin θ • e, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖Real.cos θ • c₁.1 - Real.sin θ • e‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_coe_s2, he_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        inner_smul_right, hc₁e, mul_zero, mul_zero, mul_zero, sub_zero]
      linarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (Real.cos θ • c₁.1 - Real.sin θ • e)])⟩
  set θ₀ : ℝ := Real.arccos t
  have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr ht.2
  have hθ₀_lt : θ₀ < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr ht.1
  have hcosθ₀ : Real.cos θ₀ = t := Real.cos_arccos (by linarith [ht.1]) ht.2.le
  have hsinθ₀ : 0 < Real.sin θ₀ :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀_pos (by linarith [Real.pi_pos])
  have hγ_c₂ : ∀ θ, ⟪(γ θ).1, c₂.1⟫ = Real.cos θ * ⟪c₁.1, c₂.1⟫ - Real.sin θ * ‖v‖ := fun θ ↦ by
    simp only [γ, inner_sub_left, real_inner_smul_left, hc₂e]
  have hγ_c₂_lt : ⟪(γ θ₀).1, c₂.1⟫ < t := by
    rw [hγ_c₂, hcosθ₀]; nlinarith [ht.1, mul_pos hsinθ₀ hv_pos]
  have hcont : Continuous (fun θ : ℝ ↦ ⟪(γ θ).1, c₂.1⟫) := by
    simp_rw [hγ_c₂]
    exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hcont continuous_const) θ₀ hγ_c₂_lt
  set θ : ℝ := max (θ₀ / 2) (θ₀ - δ / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (half_pos hθ₀_pos) (le_max_left _ _)
  have hθ_lt : θ < θ₀ := max_lt (by linarith) (by linarith)
  have hθ_ball : θ ∈ Metric.ball θ₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hθ_lt)]
    linarith [le_max_right (θ₀ / 2) (θ₀ - δ / 2)]
  have hmem₁ : γ θ ∈ Metric.openSphericalCap c₁.1 t ∩ {x : S2 | ⟪x.1, n⟫ = 0} := by
    refine ⟨mem_openSphericalCap.mpr ?_, ?_⟩
    · have hec₁ : ⟪e, c₁.1⟫ = 0 := by rw [real_inner_comm, hc₁e]
      simp only [γ, inner_sub_left, real_inner_smul_left, inner_self_s2, mul_one, hec₁, mul_zero,
        sub_zero]
      rw [← hcosθ₀]
      exact Real.strictAntiOn_cos ⟨hθ_pos.le, by linarith [Real.pi_pos]⟩
        ⟨hθ₀_pos.le, by linarith [Real.pi_pos]⟩ hθ_lt
    · simp only [γ, mem_ofPred_eq, inner_sub_left, real_inner_smul_left, hc₁n, hen, mul_zero,
        sub_zero]
  have hmem₂ : γ θ ∈ Metric.openSphericalCap c₂.1 t := (heq ▸ hmem₁).1
  linarith [mem_openSphericalCap.mp hmem₂, show ⟪(γ θ).1, c₂.1⟫ < t from hδ hθ_ball]

private lemma lipschitz_rado_hemisphere {L : ℝ} (hL : 0 < L) (hL_lt : L < 2 * Real.pi)
    {η : ℝ → S2} (hclosed : η 0 = η L)
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|) :
    ∃ u : S2, η '' Icc 0 L ⊆ Metric.openHemisphere (u : E3) := by
  have hab_dist : sphericalDist (η 0) (η (L / 2)) < Real.pi := by
    have h := hlip 0 ⟨le_refl 0, hL.le⟩ (L / 2) ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos (by linarith)] at h; linarith
  have hab_ne : η 0 ≠ -(η (L / 2)) := fun hneg ↦ by
    rw [hneg, sphericalDist_neg_left, sphericalDist_self, sub_zero] at hab_dist
    exact lt_irrefl _ hab_dist
  refine ⟨slerp (η 0) (η (L / 2)) (1 / 2), ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  rw [mem_openHemisphere, coe_slerp_half_eq_inv_norm_smul hab_ne, inner_smul_right]
  have hnorm_pos : 0 < ‖(η 0 : E3) + (η (L / 2) : E3)‖ := norm_pos_iff.mpr fun h0 ↦
    hab_ne (Subtype.ext (eq_neg_of_add_eq_zero_left h0))
  refine mul_pos (inv_pos.mpr hnorm_pos) ?_
  rw [inner_add_right, ← cos_sphericalDist (η s) (η 0), ← cos_sphericalDist (η s) (η (L / 2)),
    Real.cos_add_cos]
  set α : ℝ := sphericalDist (η s) (η 0)
  set β : ℝ := sphericalDist (η s) (η (L / 2))
  have hα_nn : 0 ≤ α := sphericalDist_nonneg _ _
  have hβ_nn : 0 ≤ β := sphericalDist_nonneg _ _
  have hsum : α + β ≤ L / 2 := by
    by_cases hmid : s ≤ L / 2
    · have h1 := hlip s hs 0 ⟨le_refl 0, hL.le⟩
      have h2 := hlip s hs (L / 2) ⟨by linarith, by linarith⟩
      rw [sub_zero, abs_of_nonneg hs.1] at h1; rw [abs_of_nonpos (by linarith)] at h2; linarith
    · push Not at hmid
      have h1 : α ≤ L - s := by
        have h := hlip s hs L ⟨hL.le, le_refl L⟩
        rw [← hclosed, abs_of_nonpos (by linarith [hs.2])] at h; linarith
      have h2 := hlip s hs (L / 2) ⟨by linarith, by linarith⟩
      rw [abs_of_nonneg (by linarith)] at h2; linarith
  have hcos1 : 0 < Real.cos ((α + β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos2 : 0 < Real.cos ((α - β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  positivity

private lemma convex_and_int_of_isoperimetric_eq
    {D : Set S2} (hopen : IsOpen D) (hconn : IsConnected D)
    (hA : (σ D).toReal < 2 * Real.pi) {L : ℝ} (hL : 0 < L)
    {η : ℝ → S2} (hclosed : η 0 = η L) (hinj : Set.InjOn η (Ico 0 L))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2) :
    ∃ v : S2, closure D ⊆ Metric.openHemisphere (v : E3) ∧
      Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)} ∧
      D = interior (closure D) := by
  have hL_lt : L < 2 * Real.pi := by nlinarith [Real.pi_pos]
  obtain ⟨u, hu⟩ := lipschitz_rado_hemisphere hL hL_lt hclosed hlip
  have hcl : closure D ⊆ Metric.openHemisphere (u : E3) :=
    closure_subset_openHemisphere_of_frontier_subset hopen hA (hfr ▸ hu)
  obtain ⟨hconv, hDint⟩ := convex_radialCone_closure_of_isoperimetric_eq
    hopen hconn hcl hA hL hclosed hinj hlip hfr heq
  exact ⟨u, hcl, hconv, hDint⟩

private lemma slerp_half_eq_of_add_eq_pos_smul {P Q O : S2} (hPQn : P ≠ -Q)
    {c : ℝ} (hc : 0 < c) (hadd : P.1 + Q.1 = c • O.1) : slerp P Q (1 / 2) = O := by
  apply Subtype.ext
  rw [coe_slerp_half_eq_inv_norm_smul hPQn, hadd, norm_smul, Real.norm_of_nonneg hc.le,
    norm_coe_s2, mul_one, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

/-! ### Part 2: Three-Stage Reflection Symmetrization Rigidity -/

/-- Stage 1: A doubly reflection-symmetric convex isoperimetric extremal with area `< 2π` is an
open spherical cap centered at the intersection `O` of its two orthogonal symmetry great circles. -/
private lemma eq_openSphericalCap_of_doubly_symmetric_isoperimetric_eq
    {D : Set S2} (hopen : IsOpen D)
    {v : S2} (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    (hDint : D = interior (closure D))
    (hA : (σ D).toReal < 2 * Real.pi) {L : ℝ} (hL : 0 < L)
    {η : ℝ → S2} (hclosed : η 0 = η L) (hinj : Set.InjOn η (Ico 0 L))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2)
    {n₁ n₂ : E3} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) (hn₁₂ : ⟪n₁, n₂⟫ = 0)
    (hsym₁ : (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1 '' D = D)
    (hsym₂ : (Submodule.reflection (ℝ ∙ n₂)ᗮ).sphereEquiv 1 '' D = D)
    {O : S2} (hOD : O ∈ D) (hOn₁ : ⟪O.1, n₁⟫ = 0) (hOn₂ : ⟪O.1, n₂⟫ = 0) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      D = Metric.openSphericalCap (O : E3) t ∧
      frontier D = {x : S2 | ⟪x.1, O.1⟫ = t} := by
  have hn₁_ne : n₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₁; norm_num at hn₁
  let τ₁ := (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1
  let τ₂ := (Submodule.reflection (ℝ ∙ n₂)ᗮ).sphereEquiv 1
  let eO : E3 ≃ₗᵢ[ℝ] E3 :=
    (Submodule.reflection (ℝ ∙ n₁)ᗮ).trans (Submodule.reflection (ℝ ∙ n₂)ᗮ)
  let ρO := eO.sphereEquiv 1
  have heO_apply : ∀ x : E3, eO x = (2 * ⟪O.1, x⟫) • O.1 - x := fun x ↦ by
    have hrep := orthonormal_repr_fin3 (norm_coe_s2 O) hn₁ hn₂ hOn₁ hOn₂ hn₁₂ x
    have hn₂₁ : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm, hn₁₂]
    dsimp only [eO]
    rw [LinearIsometryEquiv.trans_apply, refl_apply_of_norm_eq_one hn₁,
      refl_apply_of_norm_eq_one hn₂, inner_sub_right, inner_smul_right, hn₂₁, mul_zero, sub_zero]
    apply eq_of_sub_eq_zero
    rw [show x - (2 * ⟪n₁, x⟫) • n₁ - (2 * ⟪n₂, x⟫) • n₂ - ((2 * ⟪O.1, x⟫) • O.1 - x) =
      (2 : ℝ) • (x - (⟪O.1, x⟫ • O.1 + ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂)) by module,
      ← hrep, sub_self, smul_zero]
  have hρO_eq : ∀ x : S2, ρO x = τ₂ (τ₁ x) := fun x ↦ Subtype.ext (by
    simp only [ρO, τ₁, τ₂, eO, LinearIsometryEquiv.coe_sphereEquiv_apply,
      LinearIsometryEquiv.trans_apply])
  have hρO_D : ρO '' D = D := by
    have h1 : ρO '' D = τ₂ '' (τ₁ '' D) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨τ₁ x, ⟨x, hx, rfl⟩, (hρO_eq x).symm⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, hρO_eq x⟩
    rw [h1, hsym₁, hsym₂]
  have hρO_cl : ρO '' closure D = closure D := by rw [image_closure_sphereEquiv, hρO_D]
  have hρO_fr : ρO '' frontier D = frontier D := by rw [image_frontier_sphereEquiv, hρO_D]
  have hτ₁_fr : τ₁ '' frontier D = frontier D := by rw [image_frontier_sphereEquiv, hsym₁]
  have hτ₂_fr : τ₂ '' frontier D = frontier D := by rw [image_frontier_sphereEquiv, hsym₂]
  have hclO : closure D ⊆ Metric.openHemisphere O.1 := fun x hx ↦ by
    have hOv : 0 < ⟪O.1, v.1⟫ := mem_openHemisphere.mp (hcl (subset_closure hOD))
    have hxv : 0 < ⟪x.1, v.1⟫ := mem_openHemisphere.mp (hcl hx)
    have hρxv : 0 < ⟪(ρO x).1, v.1⟫ := mem_openHemisphere.mp (hcl (hρO_cl ▸ mem_image_of_mem _ hx))
    have hsum : ⟪x.1, v.1⟫ + ⟪(ρO x).1, v.1⟫ = 2 * ⟪O.1, x.1⟫ * ⟪O.1, v.1⟫ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply, inner_sub_left,
        real_inner_smul_left]; ring
    rw [mem_openHemisphere, real_inner_comm]; nlinarith
  obtain ⟨P, Q, hP_fr, hQ_fr, hPn₁, hQn₁, hPQ, hPQn, _, _, hfr_G₁⟩ :=
    convex_chord_inter_greatCircle hopen hcl hconv hDint hn₁_ne hOD hOn₁
  have hτ₂P_eq : τ₂ P = Q := by
    have hτ₂P_n₁ : ⟪(τ₂ P).1, n₁⟫ = 0 := by
      have hn₂₁ : ⟪n₂, n₁⟫ = 0 := by rw [real_inner_comm, hn₁₂]
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, refl_apply_of_norm_eq_one hn₂, inner_sub_left,
        real_inner_smul_left, hn₂₁, mul_zero, sub_zero, hPn₁]
    have hmem : τ₂ P ∈ ({P, Q} : Set S2) := hfr_G₁ ▸ ⟨hτ₂_fr ▸ mem_image_of_mem _ hP_fr, hτ₂P_n₁⟩
    rcases hmem with hEq | hEq
    · exfalso
      have hPn₂ : ⟪P.1, n₂⟫ = 0 := by
        have h1 := congrArg (fun w : S2 ↦ ⟪w.1, n₂⟫) hEq
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₂] at h1; linarith
      have hn₁P : ⟪n₁, P.1⟫ = 0 := by rw [real_inner_comm, hPn₁]
      have hn₂P : ⟪n₂, P.1⟫ = 0 := by rw [real_inner_comm, hPn₂]
      have hrep := orthonormal_repr_fin3 (norm_coe_s2 O) hn₁ hn₂ hOn₁ hOn₂ hn₁₂ P.1
      rw [hn₁P, hn₂P, zero_smul, zero_smul, add_zero, add_zero] at hrep
      have hnorm := congrArg norm hrep
      rw [norm_coe_s2, norm_smul, norm_coe_s2, mul_one, Real.norm_of_nonneg
        (by rw [real_inner_comm]; exact (mem_openHemisphere.mp (hclO hP_fr.1)).le)] at hnorm
      have hPO : P = O := Subtype.ext (by rw [hrep, ← hnorm, one_smul])
      have hnotD : P ∉ D := by have h := hP_fr.2; rwa [hopen.interior_eq] at h
      exact hnotD (hPO ▸ hOD)
    · exact hEq
  have hmid_PQ : slerp P Q (1 / 2) = O := by
    have hOP_pos : 0 < ⟪O.1, P.1⟫ := by
      rw [real_inner_comm]; exact mem_openHemisphere.mp (hclO hP_fr.1)
    refine slerp_half_eq_of_add_eq_pos_smul hPQn (by linarith : 0 < 2 * ⟪O.1, P.1⟫) ?_
    have hn₁P : ⟪n₁, P.1⟫ = 0 := by rw [real_inner_comm, hPn₁]
    have hrep := orthonormal_repr_fin3 (norm_coe_s2 O) hn₁ hn₂ hOn₁ hOn₂ hn₁₂ P.1
    rw [hn₁P, zero_smul, add_zero] at hrep
    rw [← hτ₂P_eq, LinearIsometryEquiv.coe_sphereEquiv_apply, refl_apply_of_norm_eq_one hn₂]
    apply eq_of_sub_eq_zero
    rw [show P.1 + (P.1 - (2 * ⟪n₂, P.1⟫) • n₂) - (2 * ⟪O.1, P.1⟫) • O.1 =
      (2 : ℝ) • (P.1 - (⟪O.1, P.1⟫ • O.1 + ⟪n₂, P.1⟫ • n₂)) by module,
      ← hrep, sub_self, smul_zero]
  have hOP_eq_OQ : ⟪O.1, P.1⟫ = ⟪O.1, Q.1⟫ := by
    rw [← hτ₂P_eq, LinearIsometryEquiv.coe_sphereEquiv_apply, refl_apply_of_norm_eq_one hn₂,
      inner_sub_right, inner_smul_right, hOn₂, mul_zero, sub_zero]
  have hle_P : ∀ R ∈ frontier D, ⟪O.1, R.1⟫ ≤ ⟪O.1, P.1⟫ := fun R hR ↦ by
    rcases lt_trichotomy 0 ⟪R.1, n₁⟫ with hpos | hzero | hneg
    · have h := inner_le_of_symmetric_isoperimetric_eq hopen hcl hconv hDint hA hL hclosed hinj
        hlip hfr heq hn₁ hsym₁ hOD hOn₁ hP_fr hQ_fr hPn₁ hQn₁ hPQ hPQn hfr_G₁ hR hpos
      rwa [hmid_PQ] at h
    · have hmem : R ∈ ({P, Q} : Set S2) := hfr_G₁ ▸ ⟨hR, hzero.symm⟩
      rcases hmem with rfl | rfl
      · exact le_rfl
      · exact hOP_eq_OQ.symm.le
    · have hτR_fr : τ₁ R ∈ frontier D := hτ₁_fr ▸ mem_image_of_mem _ hR
      have hτR_pos : 0 < ⟪(τ₁ R).1, n₁⟫ := by
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁]; linarith
      have h := inner_le_of_symmetric_isoperimetric_eq hopen hcl hconv hDint hA hL hclosed hinj
        hlip hfr heq hn₁ hsym₁ hOD hOn₁ hP_fr hQ_fr hPn₁ hQn₁ hPQ hPQn hfr_G₁ hτR_fr hτR_pos
      rw [hmid_PQ, LinearIsometryEquiv.coe_sphereEquiv_apply, refl_apply_of_norm_eq_one hn₁,
        inner_sub_right, inner_smul_right, hOn₁, mul_zero, sub_zero] at h
      exact h
  have hconst : ∀ R ∈ frontier D, ⟪R.1, O.1⟫ = ⟪O.1, P.1⟫ := fun R₀ hR₀_fr ↦ by
    rw [real_inner_comm]
    refine le_antisymm (hle_P R₀ hR₀_fr) (not_lt.mp fun hlt ↦ ?_)
    have hR₀_notD : R₀ ∉ D := by have h := hR₀_fr.2; rwa [hopen.interior_eq] at h
    have hOR₀_ne : O ≠ R₀ := fun h ↦ hR₀_notD (h ▸ hOD)
    have hOR₀_neg : O ≠ -R₀ := ne_neg_of_inner_pos (by rw [inner_self_s2]; norm_num)
      (mem_openHemisphere.mp (hclO hR₀_fr.1))
    have hcross_ne : O.1.cross R₀.1 ≠ 0 := by
      intro h0
      have hsq := EuclideanSpace.norm_sq_cross O.1 R₀.1
      rw [h0, norm_zero, zero_pow two_ne_zero, norm_coe_s2, norm_coe_s2, one_pow, mul_one] at hsq
      have h1 : ⟪O.1, R₀.1⟫ < 1 := lt_of_le_of_ne (inner_unitSphere_mem_Icc O R₀).2
        (mt (inner_unitSphere_eq_one_iff O R₀).mp hOR₀_ne)
      have h2 : -1 < ⟪O.1, R₀.1⟫ := lt_of_le_of_ne (inner_unitSphere_mem_Icc O R₀).1
        (Ne.symm (mt (inner_unitSphere_eq_neg_one_iff O R₀).mp hOR₀_neg))
      nlinarith
    set n₃₀ : E3 := ‖O.1.cross R₀.1‖⁻¹ • (O.1.cross R₀.1)
    have hn₃₀_norm : ‖n₃₀‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcross_ne)]
    have hn₃₀_ne : n₃₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₃₀_norm; norm_num at hn₃₀_norm
    have hOn₃₀ : ⟪O.1, n₃₀⟫ = 0 := by
      simp only [n₃₀, inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
    have hR₀n₃₀ : ⟪R₀.1, n₃₀⟫ = 0 := by
      simp only [n₃₀, inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
    set Q₀ : S2 := ρO R₀
    have hQ₀_fr : Q₀ ∈ frontier D := hρO_fr ▸ mem_image_of_mem _ hR₀_fr
    have hOQ₀ : ⟪O.1, Q₀.1⟫ = ⟪O.1, R₀.1⟫ := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply, inner_sub_right, inner_smul_right,
        inner_self_s2]; ring
    have hQ₀n₃₀ : ⟪Q₀.1, n₃₀⟫ = 0 := by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply, inner_sub_left,
        real_inner_smul_left, hOn₃₀, hR₀n₃₀, mul_zero, sub_zero]
    have hR₀Q₀_ne : R₀ ≠ Q₀ := fun h ↦ by
      have h1 : R₀.1 = (2 * ⟪O.1, R₀.1⟫) • O.1 - R₀.1 := by
        have := congrArg Subtype.val h
        rwa [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply] at this
      have h2 : R₀.1 = ⟪O.1, R₀.1⟫ • O.1 := by
        have : (2 : ℝ) • R₀.1 = (2 * ⟪O.1, R₀.1⟫) • O.1 := by
          rw [two_smul]; exact (eq_add_of_sub_eq h1.symm).symm
        rw [mul_smul] at this; exact smul_right_injective E3 (by norm_num) this
      have hnorm := congrArg norm h2
      rw [norm_coe_s2, norm_smul, norm_coe_s2, mul_one, Real.norm_of_nonneg
        (by rw [real_inner_comm]; exact (mem_openHemisphere.mp (hclO hR₀_fr.1)).le)] at hnorm
      exact hOR₀_ne (Subtype.ext (by rw [h2, ← hnorm, one_smul])).symm
    have hR₀Q₀_neg : R₀ ≠ -Q₀ := ne_neg_of_inner_pos (mem_openHemisphere.mp (hclO hR₀_fr.1))
      (mem_openHemisphere.mp (hclO hQ₀_fr.1))
    obtain ⟨A₀, B₀, _, _, _, _, _, _, _, hD_G₃₀, hfr_G₃₀⟩ :=
      convex_chord_inter_greatCircle hopen hcl hconv hDint hn₃₀_ne hOD hOn₃₀
    have hAB_R₀Q₀ : ({A₀, B₀} : Set S2) = {R₀, Q₀} :=
      pair_eq_of_mem_of_mem hR₀Q₀_ne (hfr_G₃₀ ▸ ⟨hR₀_fr, hR₀n₃₀⟩) (hfr_G₃₀ ▸ ⟨hQ₀_fr, hQ₀n₃₀⟩)
    have hPn₃₀_ne : ⟪P.1, n₃₀⟫ ≠ 0 := fun h0 ↦ by
      have hmem : P ∈ ({R₀, Q₀} : Set S2) := hAB_R₀Q₀ ▸ hfr_G₃₀ ▸ ⟨hP_fr, h0⟩
      rcases hmem with rfl | rfl
      · linarith
      · linarith [hOQ₀]
    set n₃ : E3 := if 0 < ⟪P.1, n₃₀⟫ then n₃₀ else -n₃₀
    have hn₃_norm : ‖n₃‖ = 1 := by
      dsimp only [n₃]; split_ifs <;> simp [hn₃₀_norm]
    have hn₃_ne : n₃ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₃_norm; norm_num at hn₃_norm
    have hOn₃ : ⟪O.1, n₃⟫ = 0 := by
      dsimp only [n₃]; split_ifs <;> simp [hOn₃₀]
    have hR₀n₃ : ⟪R₀.1, n₃⟫ = 0 := by
      dsimp only [n₃]; split_ifs <;> simp [hR₀n₃₀]
    have hQ₀n₃ : ⟪Q₀.1, n₃⟫ = 0 := by
      dsimp only [n₃]; split_ifs <;> simp [hQ₀n₃₀]
    have hPn₃ : 0 < ⟪P.1, n₃⟫ := by
      dsimp only [n₃]; split_ifs with h
      · exact h
      · rw [inner_neg_right]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hPn₃₀_ne)
    have hG₃_eq : {x : S2 | ⟪x.1, n₃⟫ = 0} = {x : S2 | ⟪x.1, n₃₀⟫ = 0} := by
      ext x; dsimp only [n₃]; split_ifs <;> simp
    have hbis₃ : (σ (D ∩ Metric.openHemisphere n₃)).toReal = (σ D).toReal / 2 := by
      have hρ_n₃ : ∀ x : S2, ⟪(ρO x).1, n₃⟫ = -⟪x.1, n₃⟫ := fun x ↦ by
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply, inner_sub_left,
          real_inner_smul_left, hOn₃, mul_zero, zero_sub]
      have himg : ρO '' (D ∩ Metric.openHemisphere n₃) = D ∩ Metric.openHemisphere (-n₃) := by
        ext x; constructor
        · rintro ⟨y, ⟨hyD, hyH⟩, rfl⟩
          exact ⟨hρO_D ▸ mem_image_of_mem _ hyD, mem_openHemisphere.mpr (by
            rw [inner_neg_right, hρ_n₃, neg_neg]; exact mem_openHemisphere.mp hyH)⟩
        · rintro ⟨hxD, hxH⟩
          have hρ_inv : ρO (ρO x) = x := Subtype.ext (by
            rw [LinearIsometryEquiv.coe_sphereEquiv_apply,
              LinearIsometryEquiv.coe_sphereEquiv_apply,
              heO_apply, heO_apply, inner_sub_right, inner_smul_right, inner_self_s2]; module)
          refine ⟨ρO x, ⟨hρO_D ▸ mem_image_of_mem _ hxD, mem_openHemisphere.mpr ?_⟩, hρ_inv⟩
          rw [hρ_n₃]; have := mem_openHemisphere.mp hxH; rw [inner_neg_right] at this; exact this
      have heq_m : σ (D ∩ Metric.openHemisphere (-n₃)) = σ (D ∩ Metric.openHemisphere n₃) := by
        rw [← himg]; exact toSphere_volume_image_sphereEquiv eO _
      have hsplit := σ_split_hemispheres_toReal hopen.measurableSet hn₃_ne
      rw [heq_m] at hsplit; linarith
    obtain ⟨hD₃_open, hD₃_conn, hD₃_sym, hD₃_area, ⟨η₃, hη₃_cl, hη₃_inj, hη₃_lip, hη₃_fr⟩, _⟩ :=
      reflection_doubling_of_convex_bisection hopen hcl hconv hDint hL hclosed hinj hlip hfr
        hn₃_norm hOD hOn₃ hbis₃ heq
    set τ₃ := (Submodule.reflection (ℝ ∙ n₃)ᗮ).sphereEquiv 1
    set D₃ : Set S2 := (D ∩ Metric.openHemisphere n₃) ∪ (D ∩ {x : S2 | ⟪x.1, n₃⟫ = 0}) ∪
      τ₃ '' (D ∩ Metric.openHemisphere n₃)
    have hD₃_area' : (σ D₃).toReal = (σ D).toReal := hD₃_area
    obtain ⟨v₃, hcl₃, hconv₃, hDint₃⟩ := convex_and_int_of_isoperimetric_eq hD₃_open hD₃_conn
      (hD₃_area'.symm ▸ hA) hL hη₃_cl hη₃_inj hη₃_lip hη₃_fr (hD₃_area'.symm ▸ heq)
    have hD₃_inter_pos : D₃ ∩ Metric.openHemisphere n₃ = D ∩ Metric.openHemisphere n₃ := by
      ext x; constructor
      · rintro ⟨((h1 | h2) | ⟨y, hy, rfl⟩), hxH⟩
        · exact h1
        · exfalso; have h2' : ⟪x.1, n₃⟫ = 0 := h2.2; linarith [mem_openHemisphere.mp hxH]
        · exfalso
          have h1 := mem_openHemisphere.mp hxH
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₃_norm] at h1
          linarith [mem_openHemisphere.mp hy.2]
      · intro hx; exact ⟨Or.inl (Or.inl hx), hx.2⟩
    have hD₃_inter_G₃ : D₃ ∩ {x : S2 | ⟪x.1, n₃⟫ = 0} = D ∩ {x : S2 | ⟪x.1, n₃⟫ = 0} := by
      ext x; constructor
      · rintro ⟨((h1 | h2) | ⟨y, hy, rfl⟩), hxG⟩
        · exfalso; have hxG' : ⟪x.1, n₃⟫ = 0 := hxG; linarith [mem_openHemisphere.mp h1.2]
        · exact h2
        · exfalso
          have hxG' : ⟪(τ₃ y).1, n₃⟫ = 0 := hxG
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₃_norm] at hxG'
          linarith [mem_openHemisphere.mp hy.2]
      · intro hx; exact ⟨Or.inl (Or.inr hx), hx.2⟩
    have hP_fr₃ : P ∈ frontier D₃ :=
      ((Set.ext_iff.mp (frontier_inter_open_eq (isOpen_openHemisphere n₃) hD₃_inter_pos) P).mpr
        ⟨hP_fr, mem_openHemisphere.mpr hPn₃⟩).1
    have hOD₃ : O ∈ D₃ := ((Set.ext_iff.mp hD₃_inter_G₃ O).mpr ⟨hOD, hOn₃⟩).1
    obtain ⟨A₃, B₃, _, _, _, _, _, _, _, _, hfr_G₃⟩ :=
      convex_chord_inter_greatCircle hD₃_open hcl₃ hconv₃ hDint₃ hn₃_ne hOD₃ hOn₃
    have hmem_fr₃ : ∀ x ∈ ({R₀, Q₀} : Set S2), x ∈ frontier D₃ := fun x hx ↦ by
      have hxG : ⟪x.1, n₃⟫ = 0 := by rcases hx with rfl | rfl <;> assumption
      have hx_notD₃ : x ∉ D₃ := fun hxD₃ ↦ by
        have hxD : x ∈ D := ((Set.ext_iff.mp hD₃_inter_G₃ x).mp ⟨hxD₃, hxG⟩).1
        rcases hx with rfl | rfl
        · exact hR₀_notD hxD
        · have hQ₀_notD : Q₀ ∉ D := by have h := hQ₀_fr.2; rwa [hopen.interior_eq] at h
          exact hQ₀_notD hxD
      have hx_clD₃ : x ∈ closure D₃ := by
        have hx_fr : x ∈ frontier D := by rcases hx with rfl | rfl <;> assumption
        have hx_in_cl_sl : x ∈ closure (D ∩ {z : S2 | ⟪z.1, n₃⟫ = 0}) := by
          rw [hG₃_eq, hD_G₃₀]
          have hpair : x ∈ ({A₀, B₀} : Set S2) := hAB_R₀Q₀.symm ▸ hx
          have hAB₀_neg : A₀ ≠ -B₀ := ne_neg_of_inner_pos
            (mem_openHemisphere.mp (hcl (hfr_G₃₀ ▸ mem_insert A₀ {B₀}).1.1))
            (mem_openHemisphere.mp (hcl (hfr_G₃₀ ▸ mem_insert_of_mem A₀ (mem_singleton B₀)).1.1))
          have hcont : Continuous (fun t : ℝ ↦ slerp A₀ B₀ t) :=
            continuous_iff_continuousAt.mpr fun t ↦
              (continuousAt_slerp hAB₀_neg t).comp_of_eq
                (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt rfl
          rcases hpair with rfl | rfl
          · have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
              rw [closure_Ioo zero_ne_one]; exact ⟨le_refl 0, zero_le_one⟩
            simpa [slerp_zero] using image_closure_subset_closure_image hcont ⟨0, h0, rfl⟩
          · have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
              rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_refl 1⟩
            simpa [slerp_one hAB₀_neg] using image_closure_subset_closure_image hcont ⟨1, h1, rfl⟩
        exact closure_mono (fun z hz ↦ (hD₃_inter_G₃.symm ▸ hz).1) hx_in_cl_sl
      exact ⟨hx_clD₃, by rwa [hD₃_open.interior_eq]⟩
    have hR₀_fr₃ : R₀ ∈ frontier D₃ := hmem_fr₃ R₀ (mem_insert _ _)
    have hQ₀_fr₃ : Q₀ ∈ frontier D₃ := hmem_fr₃ Q₀ (mem_insert_of_mem _ (mem_singleton _))
    have hfr_G₃_eq : frontier D₃ ∩ {x : S2 | ⟪x.1, n₃⟫ = 0} = {R₀, Q₀} :=
      hfr_G₃.trans (pair_eq_of_mem_of_mem hR₀Q₀_ne (hfr_G₃ ▸ ⟨hR₀_fr₃, hR₀n₃⟩)
        (hfr_G₃ ▸ ⟨hQ₀_fr₃, hQ₀n₃⟩))
    have hmid_R₀Q₀ : slerp R₀ Q₀ (1 / 2) = O := by
      have hOR₀_pos : 0 < ⟪O.1, R₀.1⟫ := by
        rw [real_inner_comm]; exact mem_openHemisphere.mp (hclO hR₀_fr.1)
      refine slerp_half_eq_of_add_eq_pos_smul hR₀Q₀_neg (by linarith : 0 < 2 * ⟪O.1, R₀.1⟫) ?_
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply, heO_apply]; module
    have hhinge := inner_le_of_symmetric_isoperimetric_eq hD₃_open hcl₃ hconv₃ hDint₃
      (hD₃_area'.symm ▸ hA) hL hη₃_cl hη₃_inj hη₃_lip hη₃_fr (hD₃_area'.symm ▸ heq)
      hn₃_norm hD₃_sym hOD₃ hOn₃ hR₀_fr₃ hQ₀_fr₃ hR₀n₃ hQ₀n₃ hR₀Q₀_ne hR₀Q₀_neg hfr_G₃_eq
      hP_fr₃ hPn₃
    rw [hmid_R₀Q₀] at hhinge; linarith
  obtain ⟨ht, hfr_eq, hD_eq⟩ := eq_openSphericalCap_of_inner_const_on_frontier hL
    (continuousOn_of_sphericalDist_lip hlip) hclosed hinj hopen hclO hOD hfr hconst
  exact ⟨⟪O.1, P.1⟫, ht, hD_eq, hfr_eq⟩

/-- Stage 2: A singly reflection-symmetric convex isoperimetric extremal with area `< 2π` is an
open spherical cap. -/
private lemma eq_openSphericalCap_of_symmetric_isoperimetric_eq
    {D : Set S2} (hopen : IsOpen D) (hconn : IsConnected D)
    {v : S2} (hcl : closure D ⊆ Metric.openHemisphere (v : E3))
    (hconv : Convex ℝ {w : E3 | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : E3)})
    (hDint : D = interior (closure D))
    (hA : (σ D).toReal < 2 * Real.pi) {L : ℝ} (hL : 0 < L)
    {η : ℝ → S2} (hclosed : η 0 = η L) (hinj : Set.InjOn η (Ico 0 L))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2)
    {n₁ : E3} (hn₁ : ‖n₁‖ = 1)
    (hsym₁ : (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1 '' D = D) :
    ∃ c : S2, ∃ t ∈ Ioo (0 : ℝ) 1,
      D = Metric.openSphericalCap (c : E3) t ∧
      frontier D = {x : S2 | ⟪x.1, c.1⟫ = t} := by
  have hn₁_ne : n₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn₁; norm_num at hn₁
  let τ₁ := (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1
  obtain ⟨x₀, hx₀D⟩ := hconn.nonempty
  have hτ₁x₀D : τ₁ x₀ ∈ D := hsym₁ ▸ mem_image_of_mem _ hx₀D
  have hx₀_neg : x₀ ≠ -(τ₁ x₀) := ne_neg_of_inner_pos
    (mem_openHemisphere.mp (hcl (subset_closure hx₀D)))
    (mem_openHemisphere.mp (hcl (subset_closure hτ₁x₀D)))
  set O₀ : S2 := slerp x₀ (τ₁ x₀) (1 / 2)
  have hO₀D : O₀ ∈ D := slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint
    hx₀D (subset_closure hτ₁x₀D) (by norm_num) (by norm_num)
  have hO₀n₁ : ⟪O₀.1, n₁⟫ = 0 := by
    rw [coe_slerp_half_eq_inv_norm_smul hx₀_neg, real_inner_smul_left, inner_add_left,
      LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁, add_neg_cancel, mul_zero]
  obtain ⟨P, Q, hP_fr, hQ_fr, hPn₁, hQn₁, hPQ, hPQn, _, hD_G₁, _⟩ :=
    convex_chord_inter_greatCircle hopen hcl hconv hDint hn₁_ne hO₀D hO₀n₁
  have hpos_ne : (D ∩ Metric.openHemisphere n₁).Nonempty :=
    exists_mem_openHemisphere_of_isOpen_mem_greatCircle hopen hn₁ hO₀D hO₀n₁
  obtain ⟨_, _, _, hvP_D, _⟩ :=
    symmetric_supporting_tangent hopen hcl hconv hDint hn₁ hsym₁ hpos_ne hP_fr hQ_fr hPn₁ hQn₁ hPQ
  obtain ⟨_, _, _, hvQ_D, _⟩ :=
    symmetric_supporting_tangent hopen hcl hconv hDint hn₁ hsym₁ hpos_ne hQ_fr hP_fr hQn₁ hPn₁
      hPQ.symm
  obtain ⟨n₂, O, hn₂, hn₁₂, hOD, hOn₁, hOn₂, hbis₂⟩ :=
    exists_perp_area_bisecting_greatCircle hopen hPn₁ hQn₁ hPQ hPQn
      (fun z hz ↦ (hD_G₁.symm ▸ hz).1) hvP_D hvQ_D ⟨O₀, hO₀D⟩
  obtain ⟨hDp_open, hDp_conn, hDp_sym₂, hDp_area, ⟨ηp, hηp_cl, hηp_inj, hηp_lip, hηp_fr⟩,
    hDm_open, hDm_conn, hDm_sym₂, hDm_area, ⟨ηm, hηm_cl, hηm_inj, hηm_lip, hηm_fr⟩, hpres⟩ :=
    reflection_doubling_of_convex_bisection hopen hcl hconv hDint hL hclosed hinj hlip hfr
      hn₂ hOD hOn₂ hbis₂ heq
  obtain ⟨hDp_sym₁, hDm_sym₁⟩ := hpres n₁ hn₁₂ hsym₁
  set τ₂ := (Submodule.reflection (ℝ ∙ n₂)ᗮ).sphereEquiv 1
  set Dp : Set S2 := (D ∩ Metric.openHemisphere n₂) ∪ (D ∩ {x : S2 | ⟪x.1, n₂⟫ = 0}) ∪
    τ₂ '' (D ∩ Metric.openHemisphere n₂)
  set Dm : Set S2 := (D ∩ Metric.openHemisphere (-n₂)) ∪ (D ∩ {x : S2 | ⟪x.1, n₂⟫ = 0}) ∪
    τ₂ '' (D ∩ Metric.openHemisphere (-n₂))
  have hDp_area' : (σ Dp).toReal = (σ D).toReal := hDp_area
  have hDm_area' : (σ Dm).toReal = (σ D).toReal := hDm_area
  obtain ⟨vp, hclp, hconvp, hDintp⟩ := convex_and_int_of_isoperimetric_eq hDp_open hDp_conn
    (hDp_area'.symm ▸ hA) hL hηp_cl hηp_inj hηp_lip hηp_fr (hDp_area'.symm ▸ heq)
  obtain ⟨vm, hclm, hconvm, hDintm⟩ := convex_and_int_of_isoperimetric_eq hDm_open hDm_conn
    (hDm_area'.symm ▸ hA) hL hηm_cl hηm_inj hηm_lip hηm_fr (hDm_area'.symm ▸ heq)
  have hODp : O ∈ Dp := Or.inl (Or.inr ⟨hOD, hOn₂⟩)
  have hODm : O ∈ Dm := Or.inl (Or.inr ⟨hOD, hOn₂⟩)
  obtain ⟨tp, htp, hDp_cap, hDp_fr⟩ := eq_openSphericalCap_of_doubly_symmetric_isoperimetric_eq
    hDp_open hclp hconvp hDintp (hDp_area'.symm ▸ hA) hL hηp_cl hηp_inj hηp_lip hηp_fr
    (hDp_area'.symm ▸ heq) hn₁ hn₂ hn₁₂ hDp_sym₁ hDp_sym₂ hODp hOn₁ hOn₂
  obtain ⟨tm, htm, hDm_cap, _⟩ := eq_openSphericalCap_of_doubly_symmetric_isoperimetric_eq
    hDm_open hclm hconvm hDintm (hDm_area'.symm ▸ hA) hL hηm_cl hηm_inj hηm_lip hηm_fr
    (hDm_area'.symm ▸ heq) hn₁ hn₂ hn₁₂ hDm_sym₁ hDm_sym₂ hODm hOn₁ hOn₂
  have ht_eq : tp = tm := eq_of_toSphere_volume_openSphericalCap_eq
    ⟨by linarith [htp.1], htp.2⟩ ⟨by linarith [htm.1], htm.2⟩
    (by rw [← hDp_cap, ← hDm_cap, hDp_area', hDm_area'])
  have hD_eq_Dp : D = Dp := by
    ext x
    rcases lt_trichotomy 0 ⟪x.1, n₂⟫ with hpos | hzero | hneg
    · constructor
      · intro hx; exact Or.inl (Or.inl ⟨hx, mem_openHemisphere.mpr hpos⟩)
      · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
        · exact h1.1
        · exfalso; have h2' : ⟪x.1, n₂⟫ = 0 := h2.2; linarith
        · exfalso
          rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₂] at hpos
          linarith [mem_openHemisphere.mp hy.2]
    · constructor
      · intro hx; exact Or.inl (Or.inr ⟨hx, hzero.symm⟩)
      · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
        · exfalso; linarith [mem_openHemisphere.mp h1.2]
        · exact h2.1
        · exfalso
          rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₂] at hzero
          linarith [mem_openHemisphere.mp hy.2]
    · have hiff : x ∈ D ↔ x ∈ Dm := by
        constructor
        · intro hx; exact Or.inl (Or.inl ⟨hx,
          mem_openHemisphere.mpr (by rw [inner_neg_right]; linarith)⟩)
        · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
          · exact h1.1
          · exfalso; have h2' : ⟪x.1, n₂⟫ = 0 := h2.2; linarith
          · exfalso
            rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₂] at hneg
            have := mem_openHemisphere.mp hy.2; rw [inner_neg_right] at this; linarith
      rw [hiff, hDm_cap, ← ht_eq, ← hDp_cap]
  exact ⟨O, tp, htp, hD_eq_Dp.trans hDp_cap, hD_eq_Dp ▸ hDp_fr⟩

/-- Every open connected hemispherical domain `D ⊆ S²` with surface area `< 2π` whose frontier is
a simple closed `1`-Lipschitz curve of length `L > 0` attaining equality
`L² = 4π σ(D) - σ(D)²` in the spherical isoperimetric inequality is an open spherical cap
`Metric.openSphericalCap c t` (`t ∈ (0, 1)`) with frontier `{x ∈ S² | ⟪x, c⟫ = t}`. -/
theorem eq_openSphericalCap_of_isoperimetric_eq_lt_two_pi
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hconn : IsConnected D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hA : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      D).toReal < 2 * Real.pi)
    {L : ℝ} (hL : 0 < L)
    {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Set.Icc 0 L)
    (heq : L ^ 2 = 4 * Real.pi *
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ^ 2) :
    ∃ c : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      D = Metric.openSphericalCap (c : EuclideanSpace ℝ (Fin 3)) t ∧
      frontier D = {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (c : EuclideanSpace ℝ (Fin 3))⟫_ℝ = t} := by
  change (σ D).toReal < 2 * Real.pi at hA
  change L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2 at heq
  obtain ⟨hconv, hDint⟩ := convex_radialCone_closure_of_isoperimetric_eq
    hopen hconn hcl hA hL hclosed hinj hlip hfr heq
  obtain ⟨O₀, hO₀D⟩ := hconn.nonempty
  obtain ⟨n₁, hn₁, hO₀n₁, _, hbis₁⟩ := exists_area_bisecting_greatCircle_through hopen O₀
  obtain ⟨hDp_open, hDp_conn, hDp_sym, hDp_area, ⟨ηp, hηp_cl, hηp_inj, hηp_lip, hηp_fr⟩,
    hDm_open, hDm_conn, hDm_sym, hDm_area, ⟨ηm, hηm_cl, hηm_inj, hηm_lip, hηm_fr⟩, _⟩ :=
    reflection_doubling_of_convex_bisection hopen hcl hconv hDint hL hclosed hinj hlip hfr
      hn₁ hO₀D hO₀n₁ hbis₁ heq
  set τ₁ := (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1
  set Dp : Set S2 := (D ∩ Metric.openHemisphere n₁) ∪ (D ∩ {x : S2 | ⟪x.1, n₁⟫ = 0}) ∪
    τ₁ '' (D ∩ Metric.openHemisphere n₁)
  set Dm : Set S2 := (D ∩ Metric.openHemisphere (-n₁)) ∪ (D ∩ {x : S2 | ⟪x.1, n₁⟫ = 0}) ∪
    τ₁ '' (D ∩ Metric.openHemisphere (-n₁))
  have hDp_area' : (σ Dp).toReal = (σ D).toReal := hDp_area
  have hDm_area' : (σ Dm).toReal = (σ D).toReal := hDm_area
  obtain ⟨vp, hclp, hconvp, hDintp⟩ := convex_and_int_of_isoperimetric_eq hDp_open hDp_conn
    (hDp_area'.symm ▸ hA) hL hηp_cl hηp_inj hηp_lip hηp_fr (hDp_area'.symm ▸ heq)
  obtain ⟨vm, hclm, hconvm, hDintm⟩ := convex_and_int_of_isoperimetric_eq hDm_open hDm_conn
    (hDm_area'.symm ▸ hA) hL hηm_cl hηm_inj hηm_lip hηm_fr (hDm_area'.symm ▸ heq)
  obtain ⟨cp, tp, htp, hDp_cap, hDp_fr⟩ := eq_openSphericalCap_of_symmetric_isoperimetric_eq
    hDp_open hDp_conn hclp hconvp hDintp (hDp_area'.symm ▸ hA) hL hηp_cl hηp_inj hηp_lip hηp_fr
    (hDp_area'.symm ▸ heq) hn₁ hDp_sym
  obtain ⟨cm, tm, htm, hDm_cap, _⟩ := eq_openSphericalCap_of_symmetric_isoperimetric_eq
    hDm_open hDm_conn hclm hconvm hDintm (hDm_area'.symm ▸ hA) hL hηm_cl hηm_inj hηm_lip hηm_fr
    (hDm_area'.symm ▸ heq) hn₁ hDm_sym
  have ht_eq : tp = tm := eq_of_toSphere_volume_openSphericalCap_eq
    ⟨by linarith [htp.1], htp.2⟩ ⟨by linarith [htm.1], htm.2⟩
    (by rw [← hDp_cap, ← hDm_cap, hDp_area', hDm_area'])
  have hcenter_orth : ∀ {c : S2} {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 →
      τ₁ '' Metric.openSphericalCap c.1 t = Metric.openSphericalCap c.1 t → ⟪c.1, n₁⟫ = 0 := by
    intro c t ht hsym
    have himg : τ₁ '' Metric.openSphericalCap c.1 t = Metric.openSphericalCap (τ₁ c).1 t := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mem_openSphericalCap, LinearIsometryEquiv.coe_sphereEquiv_apply,
          LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.inner_map_map]
        exact mem_openSphericalCap.mp hy
      · intro hx
        refine ⟨τ₁ x, mem_openSphericalCap.mpr ?_, refl_sphereEquiv_involutive n₁ x⟩
        have h1 := mem_openSphericalCap.mp hx
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply,
          ← (Submodule.reflection (ℝ ∙ n₁)ᗮ).inner_map_map
          x.1 (Submodule.reflection (ℝ ∙ n₁)ᗮ c.1),
          Submodule.reflection_reflection (ℝ ∙ n₁)ᗮ c.1] at h1
        dsimp only [τ₁]; rwa [LinearIsometryEquiv.coe_sphereEquiv_apply]
    have hcap_eq : Metric.openSphericalCap (τ₁ c).1 t = Metric.openSphericalCap c.1 t :=
      himg.symm.trans hsym
    have hτc : τ₁ c = c := eq_of_openSphericalCap_inter_eq (n := 0) ht (inner_zero_right _)
      (inner_zero_right _) (by simpa [inner_zero_right] using hcap_eq)
    have h1 := congrArg (fun w : S2 ↦ ⟪w.1, n₁⟫) hτc
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at h1; linarith
  have hcpn₁ : ⟪cp.1, n₁⟫ = 0 := hcenter_orth htp (hDp_cap ▸ hDp_sym)
  have hcmn₁ : ⟪cm.1, n₁⟫ = 0 := hcenter_orth htm (hDm_cap ▸ hDm_sym)
  have hG_eq : Metric.openSphericalCap cp.1 tp ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} =
      Metric.openSphericalCap cm.1 tp ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} := by
    have hDpG : Dp ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} = D ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} := by
      ext x; constructor
      · rintro ⟨((h1 | h2) | ⟨y, hy, rfl⟩), hxG⟩
        · exfalso; have hxG' : ⟪x.1, n₁⟫ = 0 := hxG; linarith [mem_openHemisphere.mp h1.2]
        · exact h2
        · exfalso
          have hxG' : ⟪(τ₁ y).1, n₁⟫ = 0 := hxG
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at hxG'
          linarith [mem_openHemisphere.mp hy.2]
      · intro hx; exact ⟨Or.inl (Or.inr hx), hx.2⟩
    have hDmG : Dm ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} = D ∩ {x : S2 | ⟪x.1, n₁⟫ = 0} := by
      ext x; constructor
      · rintro ⟨((h1 | h2) | ⟨y, hy, rfl⟩), hxG⟩
        · exfalso; have hxG' : ⟪x.1, n₁⟫ = 0 := hxG
          have := mem_openHemisphere.mp h1.2; rw [inner_neg_right] at this; linarith
        · exact h2
        · exfalso
          have hxG' : ⟪(τ₁ y).1, n₁⟫ = 0 := hxG
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at hxG'
          have := mem_openHemisphere.mp hy.2; rw [inner_neg_right] at this; linarith
      · intro hx; exact ⟨Or.inl (Or.inr hx), hx.2⟩
    rw [← hDp_cap, ht_eq, ← hDm_cap, hDpG, hDmG]
  have hc_eq : cp = cm := eq_of_openSphericalCap_inter_eq htp hcpn₁ hcmn₁ hG_eq
  have hD_eq_Dp : D = Dp := by
    ext x
    rcases lt_trichotomy 0 ⟪x.1, n₁⟫ with hpos | hzero | hneg
    · constructor
      · intro hx; exact Or.inl (Or.inl ⟨hx, mem_openHemisphere.mpr hpos⟩)
      · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
        · exact h1.1
        · exfalso; have h2' : ⟪x.1, n₁⟫ = 0 := h2.2; linarith
        · exfalso
          rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at hpos
          linarith [mem_openHemisphere.mp hy.2]
    · constructor
      · intro hx; exact Or.inl (Or.inr ⟨hx, hzero.symm⟩)
      · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
        · exfalso; linarith [mem_openHemisphere.mp h1.2]
        · exact h2.1
        · exfalso
          rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at hzero
          linarith [mem_openHemisphere.mp hy.2]
    · have hiff : x ∈ D ↔ x ∈ Dm := by
        constructor
        · intro hx; exact Or.inl (Or.inl ⟨hx,
          mem_openHemisphere.mpr (by rw [inner_neg_right]; linarith)⟩)
        · rintro ((h1 | h2) | ⟨y, hy, hyx⟩)
          · exact h1.1
          · exfalso; have h2' : ⟪x.1, n₁⟫ = 0 := h2.2; linarith
          · exfalso
            rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hn₁] at hneg
            have := mem_openHemisphere.mp hy.2; rw [inner_neg_right] at this; linarith
      rw [hiff, hDm_cap, ← hc_eq, ← ht_eq, ← hDp_cap]
  exact ⟨cp, tp, htp, hD_eq_Dp.trans hDp_cap, hD_eq_Dp ▸ hDp_fr⟩

end PaperLib.InnerProductGeometry
