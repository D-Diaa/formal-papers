module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import PaperLib.Geometry.Sphere.SphericalBrunnMinkowski
import PaperLib.Geometry.Sphere.SphericalConvexChord

/-!
# Reflection Doubling of Convex Spherical Isoperimetric Extremals

Reflection doubling of open spherically convex domains `D ⊆ S² ⊆ EuclideanSpace ℝ (Fin 3)` across
area-bisecting great circles under standard Lean axioms: openness, connectedness, frontier
decomposition, area preservation, simple closed 1-Lipschitz frontier parametrization of equal
length, and preservation of orthogonal reflection symmetries.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace RealInnerProductSpace

open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private noncomputable def σ : Measure S2 := (volume : Measure E3).toSphere

private instance instIsFiniteMeasureσ : IsFiniteMeasure σ where
  measure_univ_lt_top := by
    change (volume : Measure E3).toSphere Set.univ < ⊤
    rw [toSphere_volume_univ_fin3]; exact ENNReal.ofReal_lt_top

private lemma σ_ne_top (s : Set S2) : σ s ≠ ⊤ := measure_ne_top σ s

private lemma sphereEquiv_eq_homeo (e : E3 ≃ₗᵢ[ℝ] E3) :
    (e.sphereEquiv 1 : S2 → S2) = e.sphereHomeomorph 1 :=
  funext fun x ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereHomeomorph_apply])

private lemma norm_coe_s2 (x : S2) : ‖(x : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2

private lemma σ_pos_of_isOpen_nonempty {U : Set S2} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < σ U := by
  obtain ⟨x₀, hx₀⟩ := hne; obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  by_contra hnot
  have hB0 : σ (ball x₀ r) = 0 := measure_mono_null hball (le_antisymm (not_lt.mp hnot) zero_le)
  let e : S2 → (E3 ≃ₗᵢ[ℝ] E3) := fun y ↦ Classical.choose
    (LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) x₀.2 y.2)
  have he : ∀ y : S2, (e y).sphereEquiv 1 x₀ = y := fun y ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact Classical.choose_spec
      (LinearIsometryEquiv.exists_linearIsometryEquiv_sphere_apply_eq (𝕜 := ℝ) x₀.2 y.2))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : S2 ↦ (e y).sphereEquiv 1 '' ball x₀ r)
    (fun y ↦ by rw [sphereEquiv_eq_homeo]; exact ((e y).sphereHomeomorph 1).isOpenMap _ isOpen_ball)
    (fun y _ ↦ mem_iUnion.mpr ⟨y, x₀, mem_ball_self hr, he y⟩)
  have huniv0 : σ Set.univ = 0 := le_antisymm ((measure_mono ht).trans
    ((measure_biUnion_finset_le t _).trans (by
      rw [Finset.sum_eq_zero]; intro y _
      change (volume : Measure E3).toSphere _ = 0
      rw [toSphere_volume_image_sphereEquiv]; exact hB0))) zero_le
  have h4pi : (0 : ℝ≥0∞) < σ Set.univ := by
    change (0 : ℝ≥0∞) < (volume : Measure E3).toSphere Set.univ
    rw [toSphere_volume_univ_fin3]; exact ENNReal.ofReal_pos.mpr (by positivity)
  exact h4pi.ne' huniv0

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

private lemma refl_apply_of_norm_eq_one {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    Submodule.reflection (ℝ ∙ n)ᗮ x = x - (2 * ⟪n, x⟫) • n := by
  have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ n) x
  have hsp : (ℝ ∙ n).starProjection x = ⟪n, x⟫ • n := by
    simp [Submodule.starProjection_singleton, hn]
  have horth : (ℝ ∙ n)ᗮ.starProjection x = x - ⟪n, x⟫ • n := eq_sub_of_add_eq' (hsp ▸ hsum)
  rw [Submodule.reflection_apply, horth]; module

private lemma refl_involutive (n x : E3) :
    Submodule.reflection (ℝ ∙ n)ᗮ (Submodule.reflection (ℝ ∙ n)ᗮ x) = x :=
  Submodule.reflection_reflection (ℝ ∙ n)ᗮ x

private lemma refl_eq_self_of_inner_eq_zero {n x : E3} (hx : ⟪n, x⟫ = 0) :
    Submodule.reflection (ℝ ∙ n)ᗮ x = x :=
  Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rwa [real_inner_comm]))

private lemma inner_refl_right (n x y : E3) :
    ⟪x, Submodule.reflection (ℝ ∙ n)ᗮ y⟫ = ⟪Submodule.reflection (ℝ ∙ n)ᗮ x, y⟫ := by
  have h := (Submodule.reflection (ℝ ∙ n)ᗮ).inner_map_map x (Submodule.reflection (ℝ ∙ n)ᗮ y)
  rw [refl_involutive] at h; exact h.symm

private lemma inner_refl_self_left {n : E3} (hn : ‖n‖ = 1) (x : E3) :
    ⟪Submodule.reflection (ℝ ∙ n)ᗮ x, n⟫ = -⟪x, n⟫ := by
  rw [refl_apply_of_norm_eq_one hn, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one, real_inner_comm x n]; ring

private lemma refl_neg (n : E3) :
    Submodule.reflection (ℝ ∙ (-n))ᗮ = Submodule.reflection (ℝ ∙ n)ᗮ := by
  apply LinearIsometryEquiv.ext; intro x
  have hsp : (ℝ ∙ (-n)).starProjection x = (ℝ ∙ n).starProjection x := by
    rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton,
      inner_neg_left, norm_neg, neg_div, neg_smul, smul_neg, neg_neg]
  have h1 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ (-n)) x
  have h2 := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ n) x
  rw [Submodule.reflection_apply, Submodule.reflection_apply,
    show (ℝ ∙ (-n))ᗮ.starProjection x = (ℝ ∙ n)ᗮ.starProjection x from
      add_left_cancel ((hsp ▸ h1).trans h2.symm)]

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

private lemma sphericalDist_sphereEquiv (e : E3 ≃ₗᵢ[ℝ] E3) (x y : S2) :
    sphericalDist (e.sphereEquiv 1 x) (e.sphereEquiv 1 y) = sphericalDist x y := by
  simp only [sphericalDist_def, LinearIsometryEquiv.coe_sphereEquiv_apply,
    LinearIsometryEquiv.inner_map_map]

private lemma lipschitz_glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {f₁ f₂ : ℝ → S2}
    (h1 : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, sphericalDist (f₁ s) (f₁ t) ≤ |s - t|)
    (h2 : ∀ s ∈ Icc b c, ∀ t ∈ Icc b c, sphericalDist (f₂ s) (f₂ t) ≤ |s - t|)
    (hglue : f₁ b = f₂ b) :
    ∀ s ∈ Icc a c, ∀ t ∈ Icc a c,
      sphericalDist (if s ≤ b then f₁ s else f₂ s) (if t ≤ b then f₁ t else f₂ t) ≤ |s - t| := by
  intro s hs t ht; split_ifs with hsb htb htb
  · exact h1 s ⟨hs.1, hsb⟩ t ⟨ht.1, htb⟩
  · calc sphericalDist (f₁ s) (f₂ t)
        ≤ sphericalDist (f₁ s) (f₁ b) + sphericalDist (f₂ b) (f₂ t) := by
          rw [hglue]; exact sphericalDist_triangle _ _ _
      _ ≤ |s - b| + |b - t| := add_le_add (h1 s ⟨hs.1, hsb⟩ b ⟨hab, le_refl b⟩)
          (h2 b ⟨le_refl b, hbc⟩ t ⟨by linarith, ht.2⟩)
      _ = |s - t| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; ring
  · calc sphericalDist (f₂ s) (f₁ t)
        ≤ sphericalDist (f₂ s) (f₂ b) + sphericalDist (f₁ b) (f₁ t) := by
          rw [← hglue]; exact sphericalDist_triangle _ _ _
      _ ≤ |s - b| + |b - t| := add_le_add (h2 s ⟨by linarith, hs.2⟩ b ⟨le_refl b, hbc⟩)
          (h1 b ⟨hab, le_refl b⟩ t ⟨ht.1, htb⟩)
      _ = |s - t| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; ring
  · exact h2 s ⟨by linarith, hs.2⟩ t ⟨by linarith, ht.2⟩

private def closedRadialCone (K : Set S2) : Set E3 :=
  {w | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : E3)}

/-! ### Reflection Doubling of Convex Extremal Domains -/

private lemma exists_mem_frontier_inter_openHemisphere
    {D : Set S2} (hopen : IsOpen D) {v : S2} (hcl : closure D ⊆ openHemisphere (v : E3))
    {n_G : E3} (hnG : ‖n_G‖ = 1) {O : S2} (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫ = 0)
    (hpos : (D ∩ openHemisphere n_G).Nonempty) : (frontier D ∩ openHemisphere n_G).Nonempty := by
  obtain ⟨x, hxD, hxH⟩ := hpos
  have hvO : 0 < ⟪O.1, v.1⟫ := mem_openHemisphere.mp (hcl (subset_closure hOD))
  set t : ℝ := ⟪O.1, v.1⟫ / (2 * (|⟪n_G, v.1⟫| + 1))
  have ht_pos : 0 < t := div_pos hvO (by positivity)
  let w : E3 := -O.1 + t • n_G
  have hw_sq : ‖w‖ ^ 2 = 1 + t ^ 2 := by
    dsimp only [w]
    rw [norm_add_sq_real, norm_neg, norm_coe_s2, norm_smul, Real.norm_of_nonneg ht_pos.le, hnG,
      inner_neg_left, inner_smul_right, hOnG, mul_zero, neg_zero, mul_zero, add_zero]; ring
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hw_sq; nlinarith
  let y : S2 := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw_pos.ne']⟩
  have hyH : y ∈ openHemisphere n_G := by
    rw [mem_openHemisphere]; simp only [y, w, real_inner_smul_left, inner_add_left, inner_neg_left,
      hOnG, neg_zero, zero_add, real_inner_self_eq_norm_sq, hnG, one_pow, mul_one]
    exact mul_pos (inv_pos.mpr hnw_pos) ht_pos
  have hy_notcl : y ∉ closure D := fun hmem ↦ by
    have h1 := mem_openHemisphere.mp (hcl hmem)
    simp only [y, w, real_inner_smul_left, inner_add_left, inner_neg_left] at h1
    have h2 : 0 < -⟪O.1, v.1⟫ + t * ⟪n_G, v.1⟫ :=
      pos_of_mul_pos_right h1 (inv_nonneg.mpr hnw_pos.le)
    have h3 : t * (|⟪n_G, v.1⟫| + 1) = ⟪O.1, v.1⟫ / 2 := by
      dsimp only [t]; field_simp [show |⟪n_G, v.1⟫| + 1 ≠ 0 by positivity]
    have h4 : t * ⟪n_G, v.1⟫ ≤ t * (|⟪n_G, v.1⟫| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self ⟪n_G, v.1⟫]) ht_pos.le
    linarith
  have hxy_ne : x ≠ -y :=
    ne_neg_of_inner_pos (mem_openHemisphere.mp hxH) (mem_openHemisphere.mp hyH)
  let γ : ℝ → S2 := fun s ↦ slerp x y s
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦
    (continuousAt_slerp hxy_ne s).comp (f := fun r : ℝ ↦ (x, y, r))
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
  set T : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' closure D
  have hT_bdd : BddAbove T := ⟨1, fun _ hs ↦ hs.1.2⟩
  set s₀ : ℝ := sSup T
  have hs₀_T : s₀ ∈ T := (isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)).csSup_mem
    ⟨0, ⟨le_refl 0, zero_le_one⟩,
      by change slerp x y 0 ∈ closure D; rw [slerp_zero]; exact subset_closure hxD⟩ hT_bdd
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_T.1.2 fun h1 ↦ by
    have hmem : γ 1 ∈ closure D := by
      have h : γ s₀ ∈ closure D := hs₀_T.2
      rwa [h1] at h
    rw [show γ 1 = y from slerp_one hxy_ne] at hmem; exact hy_notcl hmem
  refine ⟨γ s₀, ⟨hs₀_T.2, fun hint ↦ ?_⟩, slerp_mem_openHemisphere hxH hyH hs₀_T.1⟩
  rw [hopen.interior_eq] at hint
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hγ_cont) s₀ hint
  set s₁ := min (s₀ + δ / 2) 1; have hs₁_gt : s₀ < s₁ := lt_min (by linarith) hs₀_lt1
  exact not_lt.mpr (le_csSup hT_bdd ⟨⟨le_trans hs₀_T.1.1 hs₁_gt.le, min_le_right _ _⟩,
    subset_closure (hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs₁_gt)]
                              linarith [min_le_left (s₀ + δ / 2) 1]))⟩) hs₁_gt

private lemma closure_inter_openHemisphere_eq {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D))
    {n_G : E3} (hpos : (D ∩ openHemisphere n_G).Nonempty) :
    closure (D ∩ openHemisphere n_G) = closure D ∩ closedHemisphere n_G := by
  refine subset_antisymm (closure_minimal (inter_subset_inter subset_closure (by
    rw [openHemisphere_def, closedHemisphere_def]
    exact openSphericalCap_subset_closedSphericalCap _ _))
    (isClosed_closure.inter (isClosed_closedHemisphere _))) fun x ⟨hxcl, hxH⟩ ↦ ?_
  obtain ⟨y₀, hy₀D, hy₀H⟩ := hpos
  have hyx_ne : y₀ ≠ -x := ne_neg_of_inner_pos
    (mem_openHemisphere.mp (hcl (subset_closure hy₀D))) (mem_openHemisphere.mp (hcl hxcl))
  have htend : Tendsto (fun t : ℝ ↦ slerp y₀ x t) (𝓝[<] (1 : ℝ)) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ ↦ slerp y₀ x t) 1 :=
      (continuousAt_slerp hyx_ne 1).comp (f := fun t : ℝ ↦ (y₀, x, t))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt
    have htend : Tendsto (fun t : ℝ ↦ slerp y₀ x t) (𝓝[<] (1 : ℝ)) (𝓝 (slerp y₀ x 1)) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [slerp_one hyx_ne] at htend
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  refine ⟨slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint hy₀D hxcl
    ht.1.le ht.2, ?_⟩
  by_cases hyx : y₀ = x; · subst hyx; rwa [slerp_self]
  rw [mem_openHemisphere, coe_slerp_of_ne_neg hyx_ne, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]
  set θ : ℝ := Real.arccos ⟪y₀.1, x.1⟫
  have hθ_mem := arccos_inner_mem_Ico_of_ne_neg hyx_ne
  have hθ_pos : 0 < θ :=
    lt_of_le_of_ne hθ_mem.1 (Ne.symm (mt (arccos_inner_eq_zero_iff y₀ x).mp hyx))
  have hc0 : 0 < slerpCoeff₀ θ t := by
    rw [slerpCoeff₀_eq_sin_div hθ_pos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr ht.2) hθ_pos)
      (by nlinarith [ht.1, hθ_pos, hθ_mem.2])) (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_mem.2)
  have hc1 : 0 ≤ slerpCoeff₁ θ t := slerpCoeff₁_nonneg hθ_mem ⟨ht.1.le, ht.2.le⟩
  nlinarith [mem_openHemisphere.mp hy₀H, mem_closedHemisphere.mp hxH]

private lemma isOpen_reflection_doubling {D : Set S2} (hopen : IsOpen D)
    {n_G : E3} (hnG : ‖n_G‖ = 1) :
    let τ := (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1
    IsOpen ((D ∩ openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪
      τ '' (D ∩ openHemisphere n_G)) := by
  intro τ; rw [isOpen_iff_mem_nhds]; intro x hx
  rcases hx with (hx | hx) | hx
  · exact Filter.mem_of_superset ((hopen.inter (isOpen_openHemisphere _)).mem_nhds hx)
      (subset_union_of_subset_left subset_union_left _)
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx.1
    refine Filter.mem_of_superset (ball_mem_nhds x hr) fun y hy ↦ ?_
    rcases lt_trichotomy 0 ⟪y.1, n_G⟫ with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hball hy, mem_openHemisphere.mpr hlt⟩)
    · exact Or.inl (Or.inr ⟨hball hy, heq.symm⟩)
    · refine Or.inr ⟨τ y, ⟨hball ?_, ?_⟩, Subtype.ext (by
        rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
        exact refl_involutive n_G y.1)⟩
      · rw [mem_ball] at hy ⊢
        have hτx : τ x = x := Subtype.ext (by
          rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
          exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact hx.2))
        rw [← hτx]
        have hd : dist (τ y) (τ x) = dist y x := by
          dsimp only [τ]
          simp only [Subtype.dist_eq, LinearIsometryEquiv.coe_sphereEquiv_apply,
            LinearIsometryEquiv.dist_map]
        rwa [hd]
      · rw [mem_openHemisphere, LinearIsometryEquiv.coe_sphereEquiv_apply,
          inner_refl_self_left hnG]; linarith
  · have hopen_img : IsOpen (τ '' (D ∩ openHemisphere n_G)) := by
      dsimp only [τ]; rw [sphereEquiv_eq_homeo]
      exact ((Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereHomeomorph 1).isOpenMap _
        (hopen.inter (isOpen_openHemisphere _))
    exact Filter.mem_of_superset (hopen_img.mem_nhds hx) subset_union_right

private lemma isConnected_reflection_doubling {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D))
    {n_G : E3} {O : S2} (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫ = 0) :
    let τ := (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1
    IsConnected ((D ∩ openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪
      τ '' (D ∩ openHemisphere n_G)) := by
  intro τ
  let H := (D ∩ openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0})
  have hOH : O ∈ H := Or.inr ⟨hOD, hOnG⟩
  have hpath : ∀ x ∈ H,
      ∃ γ : ℝ → S2, Continuous γ ∧ γ 0 = O ∧ γ 1 = x ∧ γ '' Icc (0 : ℝ) 1 ⊆ H :=
    fun x hx ↦ by
      have hxD : x ∈ D := by rcases hx with h | h <;> exact h.1
      have hxnG : 0 ≤ ⟪x.1, n_G⟫ := by
        rcases hx with h | h
        · exact (mem_openHemisphere.mp h.2).le
        · exact le_of_eq (h.2 : ⟪x.1, n_G⟫ = 0).symm
      have hOx_ne : O ≠ -x := ne_neg_of_inner_pos
        (mem_openHemisphere.mp (hcl (subset_closure hOD)))
        (mem_openHemisphere.mp (hcl (subset_closure hxD)))
      refine ⟨fun r ↦ slerp O x r, continuous_iff_continuousAt.mpr fun r ↦
        (continuousAt_slerp hOx_ne r).comp (f := fun u : ℝ ↦ (O, x, u))
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousAt,
        slerp_zero O x, slerp_one hOx_ne, ?_⟩
      rintro _ ⟨r, hr, rfl⟩
      have hrD : slerp O x r ∈ D := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · rwa [slerp_one hOx_ne]
        · exact slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint hOD
            (subset_closure hxD) hr.1 hlt
      have hr_nn : 0 ≤ ⟪(slerp O x r).1, n_G⟫ := by
        rw [coe_slerp_of_ne_neg hOx_ne, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, hOnG, mul_zero, zero_add]
        exact mul_nonneg (slerpCoeff₁_nonneg (arccos_inner_mem_Ico_of_ne_neg hOx_ne) hr) hxnG
      rcases eq_or_lt_of_le hr_nn with heq | hlt
      · exact Or.inr ⟨hrD, heq.symm⟩
      · exact Or.inl ⟨hrD, mem_openHemisphere.mpr hlt⟩
  have hH_conn : IsConnected H := by
    refine ⟨⟨O, hOH⟩,
      isPreconnected_iff_subset_of_disjoint_closed.mpr fun s t hs ht hsub hdisj ↦ ?_⟩
    have hbr : ∀ a b : Set S2, IsClosed a → IsClosed b → H ⊆ a ∪ b → H ∩ (a ∩ b) = ∅ → O ∈ a →
        H ⊆ a := fun a b ha hb hab hdj hOa x hx ↦ by
      obtain ⟨γ, hγc, hγ0, hγ1, hγsub⟩ := hpath x hx
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp
          (isPreconnected_Icc.image γ hγc.continuousOn) a b ha hb (hγsub.trans hab)
          (Set.eq_empty_of_subset (inter_subset_inter_left _ hγsub) hdj) with h1 | h2
      · exact h1 ⟨1, ⟨zero_le_one, le_refl 1⟩, hγ1⟩
      · have hOab : O ∈ H ∩ (a ∩ b) := ⟨hOH, hOa, h2 ⟨0, ⟨le_refl 0, zero_le_one⟩, hγ0⟩⟩
        rw [hdj] at hOab; exact False.elim hOab
    rcases hsub hOH with hOs | hOt
    · exact Or.inl (hbr s t hs ht hsub hdisj hOs)
    · exact Or.inr (hbr t s ht hs (by rwa [union_comm]) (by rwa [inter_comm t s]) hOt)
  have hτH_conn : IsConnected (τ '' H) := by
    dsimp only [τ]; rw [sphereEquiv_eq_homeo]
    exact hH_conn.image _
      ((Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereHomeomorph 1).continuous.continuousOn
  have hfix : ∀ x : S2, ⟪x.1, n_G⟫ = 0 → τ x = x := fun x hx ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact hx))
  have hunion : H ∪ τ '' H =
      (D ∩ openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ openHemisphere n_G) := by
    have hf : τ '' (D ∩ {x | ⟪x.1, n_G⟫ = 0}) = D ∩ {x | ⟪x.1, n_G⟫ = 0} := by
      ext x; refine ⟨fun ⟨y, ⟨hyD, hyn⟩, hyx⟩ ↦ by rw [← hyx, hfix y hyn]; exact ⟨hyD, hyn⟩,
        fun ⟨hxD, hxn⟩ ↦ ⟨x, ⟨hxD, hxn⟩, hfix x hxn⟩⟩
    dsimp only [H]; rw [image_union, hf]; ext x; simp only [mem_union]; tauto
  rw [← hunion]; exact hH_conn.union ⟨O, hOH, O, hOH, hfix O hOnG⟩ hτH_conn

private lemma frontier_reflection_doubling {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D))
    {n_G : E3} (hnG : ‖n_G‖ = 1) (hpos : (D ∩ openHemisphere n_G).Nonempty) :
    let τ := (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1
    let Dplus := (D ∩ openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪
      τ '' (D ∩ openHemisphere n_G)
    frontier Dplus = (frontier D ∩ openHemisphere n_G) ∪
      (frontier D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (frontier D ∩ openHemisphere n_G) := by
  intro τ Dplus
  have hDplus_open : IsOpen Dplus := isOpen_reflection_doubling hopen hnG
  have hcl_pos := closure_inter_openHemisphere_eq hopen hcl hconv hDint hpos
  have hcl_τpos : closure (τ '' (D ∩ openHemisphere n_G)) =
      τ '' (closure D ∩ closedHemisphere n_G) := by
    dsimp only [τ]; rw [sphereEquiv_eq_homeo,
      ← ((Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereHomeomorph 1).image_closure, hcl_pos]
  have hcl_Dplus : closure Dplus = (closure D ∩ closedHemisphere n_G) ∪
      τ '' (closure D ∩ closedHemisphere n_G) := by
    have hsub : closure (D ∩ {x : S2 | ⟪x.1, n_G⟫ = 0}) ⊆ closure D ∩ closedHemisphere n_G :=
      closure_minimal (fun x ⟨hxD, hxn⟩ ↦ ⟨subset_closure hxD,
        mem_closedHemisphere.mpr (hxn : ⟪x.1, n_G⟫ = 0).ge⟩)
        (isClosed_closure.inter (isClosed_closedHemisphere _))
    dsimp only [Dplus]
    rw [closure_union, closure_union, hcl_pos, hcl_τpos, union_eq_left.mpr hsub]
  have hτ_inv : ∀ x : S2, τ (τ x) = x := fun x ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_involutive n_G x.1)
  have hτ_inner : ∀ x : S2, ⟪(τ x).1, n_G⟫ = -⟪x.1, n_G⟫ := fun x ↦ by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hnG]
  have hDp_iff : ∀ x : S2, x ∈ Dplus ↔ (0 < ⟪x.1, n_G⟫ ∧ x ∈ D) ∨ (⟪x.1, n_G⟫ = 0 ∧ x ∈ D) ∨
      (⟪x.1, n_G⟫ < 0 ∧ τ x ∈ D) := fun x ↦ by
    simp only [Dplus, mem_union, mem_inter_iff, mem_openHemisphere, mem_ofPred_eq, mem_image]
    refine ⟨?_, ?_⟩
    · rintro ((⟨hD, hlt⟩ | ⟨hD, h0⟩) | ⟨y, ⟨hyD, hy⟩, rfl⟩)
      · exact Or.inl ⟨hlt, hD⟩
      · exact Or.inr (Or.inl ⟨h0, hD⟩)
      · exact Or.inr (Or.inr ⟨by rw [hτ_inner]; linarith, by rwa [hτ_inv]⟩)
    · rintro (⟨hlt, hD⟩ | ⟨h0, hD⟩ | ⟨hgt, hτD⟩)
      · exact Or.inl (Or.inl ⟨hD, hlt⟩)
      · exact Or.inl (Or.inr ⟨hD, h0⟩)
      · exact Or.inr ⟨τ x, ⟨hτD, by rw [hτ_inner]; linarith⟩, hτ_inv x⟩
  have hcl_iff : ∀ x : S2, x ∈ closure Dplus ↔
      (0 ≤ ⟪x.1, n_G⟫ ∧ x ∈ closure D) ∨ (⟪x.1, n_G⟫ ≤ 0 ∧ τ x ∈ closure D) := fun x ↦ by
    simp only [hcl_Dplus, mem_union, mem_inter_iff, mem_closedHemisphere, mem_image]
    refine ⟨?_, ?_⟩
    · rintro (⟨hcl, hnn⟩ | ⟨y, ⟨hycl, hynn⟩, rfl⟩)
      · exact Or.inl ⟨hnn, hcl⟩
      · exact Or.inr ⟨by rw [hτ_inner]; linarith, by rwa [hτ_inv]⟩
    · rintro (⟨hnn, hcl⟩ | ⟨hnp, hτcl⟩)
      · exact Or.inl ⟨hcl, hnn⟩
      · exact Or.inr ⟨τ x, ⟨hτcl, by rw [hτ_inner]; linarith⟩, hτ_inv x⟩
  ext x
  rw [frontier, hDplus_open.interior_eq, Set.mem_sdiff, hcl_iff, hDp_iff]
  simp only [frontier, hopen.interior_eq, mem_union, mem_inter_iff, Set.mem_sdiff,
    mem_openHemisphere, mem_ofPred_eq, mem_image]
  rcases lt_trichotomy 0 ⟪x.1, n_G⟫ with hlt | heq | hgt
  · refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hxcl⟩ | ⟨hnp, _⟩, hnot⟩
      · exact Or.inl (Or.inl ⟨⟨hxcl, fun hD ↦ hnot (Or.inl ⟨hlt, hD⟩)⟩, hlt⟩)
      · linarith
    · rintro ((⟨⟨hxcl, hxD⟩, _⟩ | ⟨_, h0⟩) | ⟨y, ⟨_, hy⟩, rfl⟩)
      · exact ⟨Or.inl ⟨hlt.le, hxcl⟩,
          by rintro (⟨_, hD⟩ | ⟨h0, _⟩ | ⟨hng, _⟩) <;> [exact hxD hD; linarith; linarith]⟩
      · linarith
      · rw [hτ_inner] at hlt; linarith
  · have h0 : ⟪x.1, n_G⟫ = 0 := heq.symm
    have hτx : τ x = x := Subtype.ext (by
      rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
      exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact h0))
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨_, hxcl⟩ | ⟨_, hτcl⟩, hnot⟩
      · exact Or.inl (Or.inr ⟨⟨hxcl, fun hD ↦ hnot (Or.inr (Or.inl ⟨h0, hD⟩))⟩, h0⟩)
      · rw [hτx] at hτcl
        exact Or.inl (Or.inr ⟨⟨hτcl, fun hD ↦ hnot (Or.inr (Or.inl ⟨h0, hD⟩))⟩, h0⟩)
    · rintro ((⟨_, hlt⟩ | ⟨⟨hxcl, hxD⟩, _⟩) | ⟨y, ⟨_, hy⟩, rfl⟩)
      · linarith
      · exact ⟨Or.inl ⟨h0.ge, hxcl⟩,
          by rintro (⟨hlt, _⟩ | ⟨_, hD⟩ | ⟨hng, _⟩) <;> [linarith; exact hxD hD; linarith]⟩
      · rw [hτ_inner] at h0; linarith
  · refine ⟨?_, ?_⟩
    · rintro ⟨⟨hnn, _⟩ | ⟨_, hτcl⟩, hnot⟩
      · linarith
      · exact Or.inr ⟨τ x, ⟨⟨hτcl, fun hD ↦ hnot (Or.inr (Or.inr ⟨hgt, hD⟩))⟩,
          by rw [hτ_inner]; linarith⟩, hτ_inv x⟩
    · rintro ((⟨_, hlt⟩ | ⟨_, h0⟩) | ⟨y, ⟨⟨hycl, hyD⟩, hypos⟩, rfl⟩)
      · linarith
      · linarith
      · exact ⟨Or.inr ⟨by rw [hτ_inner]; linarith, by rwa [hτ_inv]⟩, by
          rintro (⟨hlt, _⟩ | ⟨h0, _⟩ | ⟨_, hD⟩)
          · rw [hτ_inner] at hlt; linarith
          · rw [hτ_inner] at h0; linarith
          · rw [hτ_inv] at hD; exact hyD hD⟩

private lemma shift_closed_lipschitz_curve {L : ℝ} {η : ℝ → S2}
    (hclosed : η 0 = η L) (hinj : InjOn η (Ico 0 L))
    (hlip : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η s) (η t) ≤ |s - t|)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ico 0 L) :
    let η₁ : ℝ → S2 := fun s ↦ if s ≤ L - t₀ then η (s + t₀) else η (s + t₀ - L)
    η₁ 0 = η t₀ ∧ η₁ L = η t₀ ∧ InjOn η₁ (Ico 0 L) ∧
    (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η₁ s) (η₁ t) ≤ |s - t|) ∧
    η₁ '' Icc 0 L = η '' Icc 0 L := by
  intro η₁
  have hη₁0 : η₁ 0 = η t₀ := by
    dsimp only [η₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [ht₀.2]) h, zero_add]
  have hη₁L : η₁ L = η t₀ := by
    dsimp only [η₁]; split_ifs with h
    · have ht0 : t₀ = 0 := by linarith [ht₀.1]
      rw [ht0, add_zero, hclosed]
    · rw [show L + t₀ - L = t₀ by ring]
  have hη₁_lt : ∀ s ∈ Ico 0 L,
      η₁ s = η (if s < L - t₀ then s + t₀ else s + t₀ - L) := fun s _ ↦ by
    dsimp only [η₁]; split_ifs with h1 h2 h2
    · rfl
    · have heq : s = L - t₀ := le_antisymm h1 (not_lt.mp h2)
      rw [heq, sub_add_cancel, sub_self, hclosed]
    · linarith
    · rfl
  refine ⟨hη₁0, hη₁L, fun s hs t ht heq ↦ ?_,
    lipschitz_glue (by linarith [ht₀.2]) (by linarith [ht₀.1])
      (fun s hs t ht ↦ (hlip _ ⟨by linarith [hs.1, ht₀.1], by linarith [hs.2]⟩
        _ ⟨by linarith [ht.1, ht₀.1], by linarith [ht.2]⟩).trans_eq (by ring_nf))
      (fun s hs t ht ↦ (hlip _ ⟨by linarith [hs.1], by linarith [hs.2, ht₀.2]⟩
        _ ⟨by linarith [ht.1], by linarith [ht.2, ht₀.2]⟩).trans_eq (by ring_nf))
      (by rw [sub_add_cancel, sub_self, hclosed]), ?_⟩
  · rw [hη₁_lt s hs, hη₁_lt t ht] at heq
    have hm : ∀ u ∈ Ico 0 L, (if u < L - t₀ then u + t₀ else u + t₀ - L) ∈ Ico 0 L := fun u hu ↦ by
      split_ifs with h
      · exact ⟨by linarith [hu.1, ht₀.1], by linarith⟩
      · exact ⟨by linarith, by linarith [hu.2, ht₀.2]⟩
    have harg := hinj (hm s hs) (hm t ht) heq
    split_ifs at harg <;> linarith [hs.1, hs.2, ht.1, ht.2, ht₀.1, ht₀.2]
  · ext x; refine ⟨?_, fun ⟨u, hu, hux⟩ ↦ ?_⟩
    · rintro ⟨s, hs, rfl⟩; dsimp only [η₁]; split_ifs with h
      · exact ⟨s + t₀, ⟨by linarith [hs.1, ht₀.1], by linarith⟩, rfl⟩
      · exact ⟨s + t₀ - L, ⟨by linarith, by linarith [hs.2, ht₀.2]⟩, rfl⟩
    · subst hux; by_cases hge : t₀ ≤ u
      · refine ⟨u - t₀, ⟨by linarith, by linarith [hu.2, ht₀.1]⟩, ?_⟩
        dsimp only [η₁]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hu.2]) h, sub_add_cancel]
      · push Not at hge; rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · refine ⟨L - t₀, ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩, ?_⟩
          dsimp only [η₁]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_refl _) h,
            sub_add_cancel, hclosed]
        · refine ⟨u + L - t₀, ⟨by linarith [ht₀.2], by linarith⟩, ?_⟩
          dsimp only [η₁]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
            show u + L - t₀ + t₀ - L = u by ring]

private lemma continuousOn_of_sphericalLip {a b : ℝ} {γ : ℝ → S2}
    (hlip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, sphericalDist (γ s) (γ t) ≤ |s - t|) :
    ContinuousOn γ (Icc a b) := by
  rw [Metric.continuousOn_iff]; intro s hs ε hε
  refine ⟨ε, hε, fun t ht hst ↦ ?_⟩
  rw [Real.dist_eq] at hst
  exact (dist_le_sphericalDist_s2 _ _).trans_lt ((hlip t ht s hs).trans_lt hst)

private lemma double_arc_lipschitz {L : ℝ} (hL : 0 < L) {η₁ : ℝ → S2} (hinj₁ : InjOn η₁ (Ico 0 L))
    (hlip₁ : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η₁ s) (η₁ t) ≤ |s - t|)
    {D : Set S2} (hopen : IsOpen D) {v : S2} (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D))
    {m : E3} (hm : ‖m‖ = 1) {a b : ℝ} (hab : a < b) (ha0 : 0 ≤ a) (hbL : b ≤ L)
    (hab_ne : η₁ a ≠ η₁ b) (hPa : ⟪(η₁ a).1, m⟫ = 0) (hQb : ⟪(η₁ b).1, m⟫ = 0)
    (harc : ∀ s ∈ Ioo a b, 0 < ⟪(η₁ s).1, m⟫)
    (hcov : frontier D ∩ openHemisphere m = η₁ '' Ioo a b)
    (hends : frontier D ∩ {x | ⟪x.1, m⟫ = 0} = {η₁ a, η₁ b})
    (hD_pos : (D ∩ openHemisphere m).Nonempty)
    (harea_eq : (σ ((D ∩ openHemisphere m) ∪ (D ∩ {x | ⟪x.1, m⟫ = 0}) ∪
      ((Submodule.reflection (ℝ ∙ m)ᗮ).sphereEquiv 1) '' (D ∩ openHemisphere m))).toReal =
      (σ D).toReal)
    (heq : L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2) :
    let τm := (Submodule.reflection (ℝ ∙ m)ᗮ).sphereEquiv 1
    let Dm := (D ∩ openHemisphere m) ∪ (D ∩ {x | ⟪x.1, m⟫ = 0}) ∪ τm '' (D ∩ openHemisphere m)
    let ℓ := 2 * (b - a)
    let ζ : ℝ → S2 := fun s ↦ if s ≤ b - a then η₁ (a + s) else τm (η₁ (2 * b - a - s))
    L ≤ ℓ ∧ ζ 0 = ζ ℓ ∧ InjOn ζ (Ico 0 ℓ) ∧
    (∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, sphericalDist (ζ s) (ζ t) ≤ |s - t|) ∧
    frontier Dm = ζ '' Icc 0 ℓ := by
  intro τm Dm ℓ ζ
  have hτm_fix : ∀ x : S2, ⟪x.1, m⟫ = 0 → τm x = x := fun x hx ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact hx))
  have hτm_inner : ∀ x : S2, ⟪(τm x).1, m⟫ = -⟪x.1, m⟫ := fun x ↦ by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hm]
  have hζ0 : ζ 0 = η₁ a := by
    dsimp only [ζ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h, add_zero]
  have hζℓ : ζ ℓ = η₁ a := by
    dsimp only [ζ, ℓ]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
      show 2 * b - a - 2 * (b - a) = a by ring, hτm_fix _ hPa]
  have hζ_lip : ∀ s ∈ Icc 0 ℓ, ∀ t ∈ Icc 0 ℓ, sphericalDist (ζ s) (ζ t) ≤ |s - t| :=
    lipschitz_glue (by linarith) (by dsimp only [ℓ]; linarith)
      (fun s hs t ht ↦ (hlip₁ _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
        _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans_eq (by ring_nf))
      (fun s hs t ht ↦ by
        rw [sphericalDist_sphereEquiv]
        exact (hlip₁ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
          _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_eq
          (by rw [show (2 * b - a - s) - (2 * b - a - t) = -(s - t) by ring, abs_neg]))
      (by rw [add_sub_cancel, show 2 * b - a - (b - a) = b by ring, hτm_fix _ hQb])
  have hζ_img : frontier Dm = ζ '' Icc 0 ℓ := by
    rw [frontier_reflection_doubling hopen hcl hconv hDint hm hD_pos, hcov, hends]
    ext x; refine ⟨?_, fun ⟨s, hs, hsx⟩ ↦ ?_⟩
    · rintro ((⟨u, hu, rfl⟩ | (rfl | rfl)) | ⟨y, ⟨u, hu, rfl⟩, rfl⟩)
      · refine ⟨u - a, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
        dsimp only [ζ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hu.2]) h, add_sub_cancel]
      · exact ⟨0, ⟨le_refl 0, by linarith⟩, hζ0⟩
      · refine ⟨b - a, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [ζ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_refl _) h, add_sub_cancel]
      · refine ⟨2 * b - a - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
        dsimp only [ζ]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith [hu.2],
          show 2 * b - a - (2 * b - a - u) = u by ring]
    · subst hsx; dsimp only [ζ]; split_ifs with h1
      · rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · rw [add_zero]; exact Or.inl (Or.inr (Or.inl rfl))
        rcases eq_or_lt_of_le h1 with rfl | hlt
        · rw [add_sub_cancel]; exact Or.inl (Or.inr (Or.inr rfl))
        exact Or.inl (Or.inl ⟨a + s, ⟨by linarith, by linarith⟩, rfl⟩)
      · push Not at h1; rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · rw [show 2 * b - a - ℓ = a by dsimp only [ℓ]; ring, hτm_fix _ hPa]
          exact Or.inl (Or.inr (Or.inl rfl))
        · exact Or.inr ⟨η₁ (2 * b - a - s), ⟨2 * b - a - s, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  have hζ_inj : InjOn ζ (Ico 0 ℓ) := by
    intro s hs t ht heq; dsimp only [ζ] at heq; split_ifs at heq with h1 h2 h2
    · rcases eq_or_lt_of_le h1 with rfl | h1lt
      · rcases eq_or_lt_of_le h2 with rfl | h2lt; · rfl
        exfalso; rw [add_sub_cancel] at heq
        rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rw [add_zero] at heq; exact hab_ne heq.symm
        have := harc (a + t) ⟨by linarith, by linarith⟩; rw [← heq, hQb] at this; linarith
      · rcases eq_or_lt_of_le h2 with rfl | h2lt
        · exfalso; rw [add_sub_cancel] at heq
          rcases eq_or_lt_of_le hs.1 with rfl | hs0; · rw [add_zero] at heq; exact hab_ne heq
          have := harc (a + s) ⟨by linarith, by linarith⟩; rw [heq, hQb] at this; linarith
        · have := hinj₁ ⟨by linarith [hs.1], by linarith⟩ ⟨by linarith [ht.1], by linarith⟩ heq
          linarith
    · exfalso; push Not at h2
      have hlt : ⟪(τm (η₁ (2 * b - a - t))).1, m⟫ < 0 := by
        rw [hτm_inner]; linarith [harc (2 * b - a - t) ⟨by linarith [ht.2], by linarith⟩]
      rw [← heq] at hlt
      rcases eq_or_lt_of_le hs.1 with rfl | hs0; · rw [add_zero, hPa] at hlt; linarith
      rcases eq_or_lt_of_le h1 with rfl | h1lt; · rw [add_sub_cancel, hQb] at hlt; linarith
      linarith [harc (a + s) ⟨by linarith, by linarith⟩]
    · exfalso; push Not at h1
      have hlt : ⟪(τm (η₁ (2 * b - a - s))).1, m⟫ < 0 := by
        rw [hτm_inner]; linarith [harc (2 * b - a - s) ⟨by linarith [hs.2], by linarith⟩]
      rw [heq] at hlt
      rcases eq_or_lt_of_le ht.1 with rfl | ht0; · rw [add_zero, hPa] at hlt; linarith
      rcases eq_or_lt_of_le h2 with rfl | h2lt; · rw [add_sub_cancel, hQb] at hlt; linarith
      linarith [harc (a + t) ⟨by linarith, by linarith⟩]
    · push Not at h1 h2
      have := hinj₁ ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩
        (τm.injective heq); linarith
  have hisop := spherical_isoperimetric_ineq_of_frontier_subset_lipschitz
    (isOpen_reflection_doubling hopen hm) (by linarith : 0 ≤ ℓ) (hζ0.trans hζℓ.symm)
    hζ_lip hζ_img.subset
  dsimp only at hisop; change 4 * Real.pi * (σ Dm).toReal - (σ Dm).toReal ^ 2 ≤ ℓ ^ 2 at hisop
  rw [harea_eq, ← heq] at hisop
  exact ⟨by nlinarith, hζ0.trans hζℓ.symm, hζ_inj, hζ_lip, hζ_img⟩

private lemma area_reflection_doubling {D : Set S2} (hopen : IsOpen D)
    {m : E3} (hm : ‖m‖ = 1) (hbm : (σ (D ∩ openHemisphere m)).toReal = (σ D).toReal / 2) :
    (σ ((D ∩ openHemisphere m) ∪ (D ∩ {x | ⟪x.1, m⟫ = 0}) ∪
      ((Submodule.reflection (ℝ ∙ m)ᗮ).sphereEquiv 1) '' (D ∩ openHemisphere m))).toReal =
      (σ D).toReal := by
  let τm := (Submodule.reflection (ℝ ∙ m)ᗮ).sphereEquiv 1
  have hm_ne : m ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hm; norm_num at hm
  have hd1 : Disjoint (D ∩ openHemisphere m) (D ∩ {x | ⟪x.1, m⟫ = 0}) :=
    disjoint_left.mpr fun x h1 h2 ↦ by
      have h0 : ⟪x.1, m⟫ = 0 := h2.2; linarith [mem_openHemisphere.mp h1.2]
  have hd2 : Disjoint ((D ∩ openHemisphere m) ∪ (D ∩ {x | ⟪x.1, m⟫ = 0}))
      (τm '' (D ∩ openHemisphere m)) := disjoint_left.mpr fun x h1 ⟨y, hy, hyx⟩ ↦ by
    have hlt : ⟪x.1, m⟫ < 0 := by
      rw [← hyx, LinearIsometryEquiv.coe_sphereEquiv_apply, inner_refl_self_left hm]
      linarith [mem_openHemisphere.mp hy.2]
    rcases h1 with h1 | h1
    · linarith [mem_openHemisphere.mp h1.2]
    · have h0 : ⟪x.1, m⟫ = 0 := h1.2; linarith
  have hGm : MeasurableSet (D ∩ {x : S2 | ⟪x.1, m⟫ = 0}) := hopen.measurableSet.inter
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hτm : MeasurableSet (τm '' (D ∩ openHemisphere m)) := by
    dsimp only [τm]; rw [sphereEquiv_eq_homeo]
    exact (((Submodule.reflection (ℝ ∙ m)ᗮ).sphereHomeomorph 1).isOpenMap _
      (hopen.inter (isOpen_openHemisphere _))).measurableSet
  have hG0 : σ (D ∩ {x : S2 | ⟪x.1, m⟫ = 0}) = 0 :=
    measure_mono_null inter_subset_right (toSphere_volume_greatCircle_eq_zero hm_ne)
  rw [measure_union hd2 hτm, measure_union hd1 hGm, hG0, add_zero]
  have himg : σ (τm '' (D ∩ openHemisphere m)) = σ (D ∩ openHemisphere m) :=
    toSphere_volume_image_sphereEquiv _ _
  rw [himg, ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _)]; linarith

/-- A bisected convex spherical isoperimetric extremal domain with simple closed 1-Lipschitz
frontier of length `L` admits an oriented 1-Lipschitz reparametrization `η₁` starting and ending
at `P`, passing through `Q` at `L / 2`, and tracing `frontier D ∩ openHemisphere n_G` on
`(0, L / 2)` and `frontier D ∩ openHemisphere (-n_G)` on `(L / 2, L)`. -/
theorem exists_oriented_bisecting_frontier_arc
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {L : ℝ} (hL : 0 < L)
    {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Set.Icc 0 L)
    {n_G : EuclideanSpace ℝ (Fin 3)} (hnG : ‖n_G‖ = 1)
    {O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫_ℝ = 0)
    (hbis : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (D ∩ Metric.openHemisphere n_G)).toReal =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal / 2)
    (hbis_neg : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (D ∩ Metric.openHemisphere (-n_G))).toReal =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal / 2)
    (hpos_ne : (D ∩ Metric.openHemisphere n_G).Nonempty)
    (hneg_ne : (D ∩ Metric.openHemisphere (-n_G)).Nonempty)
    (heq : L ^ 2 = 4 * Real.pi *
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ^ 2)
    {P Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP_fr : P ∈ frontier D) (hQ_fr : Q ∈ frontier D)
    (hPnG : ⟪P.1, n_G⟫_ℝ = 0) (hQnG : ⟪Q.1, n_G⟫_ℝ = 0) (hPQ_ne : P ≠ Q)
    (hfr_G : frontier D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0} = {P, Q}) :
    ∃ η₁ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      η₁ 0 = P ∧ η₁ (L / 2) = Q ∧ η₁ L = P ∧ Set.InjOn η₁ (Set.Ico 0 L) ∧
      (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η₁ s) (η₁ t) ≤ |s - t|) ∧
      frontier D = η₁ '' Set.Icc 0 L ∧
      (∀ s ∈ Set.Ioo 0 (L / 2), 0 < ⟪(η₁ s).1, n_G⟫_ℝ) ∧
      (∀ s ∈ Set.Ioo (L / 2) L, ⟪(η₁ s).1, n_G⟫_ℝ < 0) ∧
      frontier D ∩ Metric.openHemisphere n_G = η₁ '' Set.Ioo 0 (L / 2) ∧
      frontier D ∩ Metric.openHemisphere (-n_G) = η₁ '' Set.Ioo (L / 2) L := by
  change (σ (D ∩ openHemisphere n_G)).toReal = (σ D).toReal / 2 at hbis
  change (σ (D ∩ openHemisphere (-n_G))).toReal = (σ D).toReal / 2 at hbis_neg
  change L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2 at heq
  obtain ⟨t₀, ht₀, hηt₀⟩ : ∃ t₀ ∈ Ico (0 : ℝ) L, η t₀ = P := by
    obtain ⟨t, ht, htP⟩ := hfr ▸ hP_fr
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨0, ⟨le_refl 0, hL⟩, hclosed.trans htP⟩
    · exact ⟨t, ⟨ht.1, hlt⟩, htP⟩
  obtain ⟨h0₀, hL₀, hinj₀, hlip₀, himg₀⟩ := shift_closed_lipschitz_curve hclosed hinj hlip ht₀
  set η₀ : ℝ → S2 := fun s ↦ if s ≤ L - t₀ then η (s + t₀) else η (s + t₀ - L)
  rw [hηt₀] at h0₀ hL₀; have hfr₀ : frontier D = η₀ '' Icc 0 L := hfr.trans himg₀.symm
  obtain ⟨s₀, hs₀, hη₀s₀⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) L, η₀ s₀ = Q := by
    obtain ⟨s, hs, hsQ⟩ := hfr₀ ▸ hQ_fr
    exact ⟨s, ⟨lt_of_le_of_ne hs.1 fun h0 ↦ hPQ_ne (h0₀.symm.trans (h0 ▸ hsQ)),
      lt_of_le_of_ne hs.2 fun hL' ↦ hPQ_ne (hL₀.symm.trans (hL' ▸ hsQ))⟩, hsQ⟩
  have hsgn : ∀ a b : ℝ, (a = 0 ∧ b = s₀ ∨ a = s₀ ∧ b = L) →
      (∀ s ∈ Ioo a b, 0 < ⟪(η₀ s).1, n_G⟫) ∨ (∀ s ∈ Ioo a b, ⟪(η₀ s).1, n_G⟫ < 0) := by
    intro a b hab
    have hlt : a < b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hs₀.1
      · exact hs₀.2
    have hsub : Ioo a b ⊆ Icc 0 L := fun s hs ↦ by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hs.1.le, hs.2.le.trans hs₀.2.le⟩
      · exact ⟨hs₀.1.le.trans hs.1.le, hs.2.le⟩
    have hne0 : ∀ s ∈ Ioo a b, ⟪(η₀ s).1, n_G⟫ ≠ 0 := fun s hs h0 ↦ by
      have hmem : η₀ s ∈ frontier D ∩ {x | ⟪x.1, n_G⟫ = 0} := ⟨hfr₀ ▸ ⟨s, hsub hs, rfl⟩, h0⟩
      rw [hfr_G] at hmem
      have hsIco : s ∈ Ico 0 L := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hs.1.le, hs.2.trans hs₀.2⟩
        · exact ⟨hs₀.1.le.trans hs.1.le, hs.2⟩
      rcases hmem with hP | hQ
      · have := hinj₀ hsIco ⟨le_refl 0, hL⟩ (hP.trans h0₀.symm)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hs.1, hs₀.1]
      · have := hinj₀ hsIco ⟨hs₀.1.le, hs₀.2⟩ (hQ.trans hη₀s₀.symm)
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hs.1, hs.2]
    let φ : ℝ → ℝ := fun s ↦ ⟪(η₀ s).1, n_G⟫
    have hφc : ContinuousOn φ (Ioo a b) :=
      ((continuous_subtype_val.inner continuous_const).comp_continuousOn
        (continuousOn_of_sphericalLip hlip₀)).mono hsub
    have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    rcases lt_or_gt_of_ne (hne0 _ hmid) with hneg | hpos'
    · right; intro s hs; by_contra hge; push Not at hge
      obtain ⟨r, hr, hr0⟩ := (isPreconnected_Ioo.image φ hφc).Icc_subset
        ⟨_, hmid, rfl⟩ ⟨s, hs, rfl⟩ ⟨hneg.le, (lt_of_le_of_ne hge (hne0 s hs).symm).le⟩
      exact hne0 r hr hr0
    · left; intro s hs; by_contra hle; push Not at hle
      obtain ⟨r, hr, hr0⟩ := (isPreconnected_Ioo.image φ hφc).Icc_subset
        ⟨s, hs, rfl⟩ ⟨_, hmid, rfl⟩ ⟨(lt_of_le_of_ne hle (hne0 s hs)).le, hpos'.le⟩
      exact hne0 r hr hr0
  have hfr_pos := exists_mem_frontier_inter_openHemisphere hopen hcl hnG hOD hOnG hpos_ne
  have hfr_neg := exists_mem_frontier_inter_openHemisphere hopen hcl (by rwa [norm_neg]) hOD
    (by simp [inner_neg_right, hOnG]) hneg_ne
  have horient : ∃ (η₁ : ℝ → S2) (s₁ : ℝ), s₁ ∈ Ioo 0 L ∧ η₁ 0 = P ∧ η₁ s₁ = Q ∧ η₁ L = P ∧
      InjOn η₁ (Ico 0 L) ∧
      (∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, sphericalDist (η₁ s) (η₁ t) ≤ |s - t|) ∧
      frontier D = η₁ '' Icc 0 L ∧ (∀ s ∈ Ioo 0 s₁, 0 < ⟪(η₁ s).1, n_G⟫) ∧
      (∀ s ∈ Ioo s₁ L, ⟪(η₁ s).1, n_G⟫ < 0) := by
    rcases hsgn 0 s₀ (Or.inl ⟨rfl, rfl⟩) with hpos1 | hneg1
    · rcases hsgn s₀ L (Or.inr ⟨rfl, rfl⟩) with hpos2 | hneg2
      · exfalso; obtain ⟨y, hyfr, hyH⟩ := hfr_neg; obtain ⟨s, hs, rfl⟩ := hfr₀ ▸ hyfr
        have hlt : ⟪(η₀ s).1, n_G⟫ < 0 := by
          have := mem_openHemisphere.mp hyH; rw [inner_neg_right] at this; linarith
        rcases eq_or_lt_of_le hs.1 with rfl | hs1; · rw [h0₀, hPnG] at hlt; linarith
        rcases eq_or_lt_of_le hs.2 with rfl | hs2; · rw [hL₀, hPnG] at hlt; linarith
        rcases lt_trichotomy s s₀ with h1 | rfl | h2
        · linarith [hpos1 s ⟨hs1, h1⟩]
        · rw [hη₀s₀, hQnG] at hlt; linarith
        · linarith [hpos2 s ⟨h2, hs2⟩]
      · exact ⟨η₀, s₀, hs₀, h0₀, hη₀s₀, hL₀, hinj₀, hlip₀, hfr₀, hpos1, hneg2⟩
    · rcases hsgn s₀ L (Or.inr ⟨rfl, rfl⟩) with hpos2 | hneg2
      · refine ⟨fun s ↦ η₀ (L - s), L - s₀, ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩,
          by simp [hL₀], by simp [hη₀s₀], by simp [h0₀], fun s hs t ht heq ↦ ?_,
          fun s hs t ht ↦ (hlip₀ _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
            _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_eq
            (by rw [show (L - s) - (L - t) = -(s - t) by ring, abs_neg]), ?_,
          fun s hs ↦ hpos2 (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
          fun s hs ↦ hneg1 (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
        · dsimp only at heq
          rcases eq_or_lt_of_le hs.1 with rfl | hs1
          · rcases eq_or_lt_of_le ht.1 with rfl | ht1; · rfl
            exfalso; rw [sub_zero, hL₀, ← h0₀] at heq
            have := hinj₀ ⟨le_refl 0, hL⟩ ⟨by linarith [ht.2], by linarith⟩ heq
            linarith [ht.2]
          · rcases eq_or_lt_of_le ht.1 with rfl | ht1
            · exfalso; rw [sub_zero, hL₀, ← h0₀] at heq
              have := hinj₀ ⟨by linarith [hs.2], by linarith⟩ ⟨le_refl 0, hL⟩ heq
              linarith [hs.2]
            · have := hinj₀ ⟨by linarith [hs.2], by linarith⟩ ⟨by linarith [ht.2], by linarith⟩ heq
              linarith
        · rw [hfr₀]; ext x
          exact ⟨fun ⟨u, hu, hux⟩ ↦
            ⟨L - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by simpa using hux⟩,
            fun ⟨s, hs, hsx⟩ ↦ ⟨L - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsx⟩⟩
      · exfalso; obtain ⟨y, hyfr, hyH⟩ := hfr_pos; obtain ⟨s, hs, rfl⟩ := hfr₀ ▸ hyfr
        have hgt := mem_openHemisphere.mp hyH
        rcases eq_or_lt_of_le hs.1 with rfl | hs1; · rw [h0₀, hPnG] at hgt; linarith
        rcases eq_or_lt_of_le hs.2 with rfl | hs2; · rw [hL₀, hPnG] at hgt; linarith
        rcases lt_trichotomy s s₀ with h1 | rfl | h2
        · linarith [hneg1 s ⟨hs1, h1⟩]
        · rw [hη₀s₀, hQnG] at hgt; linarith
        · linarith [hneg2 s ⟨h2, hs2⟩]
  obtain ⟨η₁, s₁, hs₁, hη₁0, hη₁s₁, hη₁L, hinj₁, hlip₁, hfr₁, hpos1, hneg2⟩ := horient
  have hcov_pos : frontier D ∩ openHemisphere n_G = η₁ '' Ioo 0 s₁ := by
    ext x; refine ⟨fun ⟨hxfr, hxH⟩ ↦ ?_, fun ⟨s, hs, hx⟩ ↦ hx ▸
      ⟨hfr₁ ▸ ⟨s, ⟨hs.1.le, hs.2.le.trans hs₁.2.le⟩, rfl⟩, mem_openHemisphere.mpr (hpos1 s hs)⟩⟩
    obtain ⟨s, hs, rfl⟩ := hfr₁ ▸ hxfr; have hgt := mem_openHemisphere.mp hxH
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hη₁0, hPnG] at hgt; exact False.elim (lt_irrefl 0 hgt)
    rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [hη₁L, hPnG] at hgt; exact False.elim (lt_irrefl 0 hgt)
    rcases lt_trichotomy s s₁ with h1 | rfl | h2
    · exact ⟨s, ⟨hs0, h1⟩, rfl⟩
    · rw [hη₁s₁, hQnG] at hgt; exact False.elim (lt_irrefl 0 hgt)
    · exact False.elim (by linarith [hneg2 s ⟨h2, hsL⟩])
  have hcov_neg : frontier D ∩ openHemisphere (-n_G) = η₁ '' Ioo s₁ L := by
    ext x; refine ⟨fun ⟨hxfr, hxH⟩ ↦ ?_, fun ⟨s, hs, hx⟩ ↦ hx ▸
      ⟨hfr₁ ▸ ⟨s, ⟨hs₁.1.le.trans hs.1.le, hs.2.le⟩, rfl⟩,
        mem_openHemisphere.mpr (by rw [inner_neg_right]; linarith [hneg2 s hs])⟩⟩
    obtain ⟨s, hs, rfl⟩ := hfr₁ ▸ hxfr
    have hlt : ⟪(η₁ s).1, n_G⟫ < 0 := by
      have := mem_openHemisphere.mp hxH; rw [inner_neg_right] at this; linarith
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hη₁0, hPnG] at hlt; exact False.elim (lt_irrefl 0 hlt)
    rcases eq_or_lt_of_le hs.2 with rfl | hsL
    · rw [hη₁L, hPnG] at hlt; exact False.elim (lt_irrefl 0 hlt)
    rcases lt_trichotomy s s₁ with h1 | rfl | h2
    · exact False.elim (by linarith [hpos1 s ⟨hs0, h1⟩])
    · rw [hη₁s₁, hQnG] at hlt; exact False.elim (lt_irrefl 0 hlt)
    · exact ⟨s, ⟨h2, hsL⟩, rfl⟩
  have hfr_G_neg : frontier D ∩ {x | ⟪x.1, -n_G⟫ = 0} = {η₁ s₁, η₁ L} := by
    have : {x : S2 | ⟪x.1, -n_G⟫ = 0} = {x : S2 | ⟪x.1, n_G⟫ = 0} := by
      ext x; simp [inner_neg_right]
    rw [this, hfr_G, hη₁s₁, hη₁L, pair_comm]
  have h1 := double_arc_lipschitz hL hinj₁ hlip₁ hopen hcl hconv hDint hnG hs₁.1 (le_refl 0)
    hs₁.2.le (by rw [hη₁0, hη₁s₁]; exact hPQ_ne) (by rw [hη₁0]; exact hPnG)
    (by rw [hη₁s₁]; exact hQnG) hpos1 hcov_pos (by rw [hη₁0, hη₁s₁]; exact hfr_G) hpos_ne
    (area_reflection_doubling hopen hnG hbis) heq
  have h2 := double_arc_lipschitz hL hinj₁ hlip₁ hopen hcl hconv hDint
    (by rwa [norm_neg] : ‖-n_G‖ = 1) hs₁.2 hs₁.1.le (le_refl L)
    (by rw [hη₁s₁, hη₁L]; exact hPQ_ne.symm)
    (by rw [hη₁s₁, inner_neg_right, hQnG, neg_zero])
    (by rw [hη₁L, inner_neg_right, hPnG, neg_zero])
    (fun s hs ↦ by rw [inner_neg_right]; linarith [hneg2 s hs]) hcov_neg hfr_G_neg hneg_ne
    (area_reflection_doubling hopen (by rwa [norm_neg]) hbis_neg) heq
  have hs₁_eq : s₁ = L / 2 := by linarith [h1.1, h2.1]
  subst hs₁_eq
  exact ⟨η₁, hη₁0, hη₁s₁, hη₁L, hinj₁, hlip₁, hfr₁, hpos1, hneg2, hcov_pos, hcov_neg⟩

/-- Reflection doubling of a bisected convex spherical isoperimetric extremal domain across a great
circle produces two open, connected, reflection-symmetric domains `Dplus` and `Dminus` of the same
area `σ(D)` with simple closed 1-Lipschitz frontiers of the same length `L`, preserving all
orthogonal reflection symmetries of `D`. -/
theorem reflection_doubling_of_convex_bisection
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {L : ℝ} (hL : 0 < L)
    {η : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hclosed : η 0 = η L) (hinj : Set.InjOn η (Set.Ico 0 L))
    (hlip : ∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (η s) (η t) ≤ |s - t|)
    (hfr : frontier D = η '' Set.Icc 0 L)
    {n_G : EuclideanSpace ℝ (Fin 3)} (hnG : ‖n_G‖ = 1)
    {O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫_ℝ = 0)
    (hbis : ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (D ∩ Metric.openHemisphere n_G)).toReal =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal / 2)
    (heq : L ^ 2 = 4 * Real.pi *
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          D).toReal -
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ^ 2) :
    let τ := (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1
    let Dplus := (D ∩ Metric.openHemisphere n_G) ∪ (D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0}) ∪
      τ '' (D ∩ Metric.openHemisphere n_G)
    let Dminus := (D ∩ Metric.openHemisphere (-n_G)) ∪ (D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0}) ∪
      τ '' (D ∩ Metric.openHemisphere (-n_G))
    IsOpen Dplus ∧ IsConnected Dplus ∧ τ '' Dplus = Dplus ∧
    ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        Dplus).toReal =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ∧
    (∃ ηp : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ηp 0 = ηp L ∧ Set.InjOn ηp (Set.Ico 0 L) ∧
      (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (ηp s) (ηp t) ≤ |s - t|) ∧
      frontier Dplus = ηp '' Set.Icc 0 L) ∧
    IsOpen Dminus ∧ IsConnected Dminus ∧ τ '' Dminus = Dminus ∧
    ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        Dminus).toReal =
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        D).toReal ∧
    (∃ ηm : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ηm 0 = ηm L ∧ Set.InjOn ηm (Set.Ico 0 L) ∧
      (∀ s ∈ Set.Icc 0 L, ∀ t ∈ Set.Icc 0 L, Metric.sphericalDist (ηm s) (ηm t) ≤ |s - t|) ∧
      frontier Dminus = ηm '' Set.Icc 0 L) ∧
    (∀ n₁ : EuclideanSpace ℝ (Fin 3), ⟪n₁, n_G⟫_ℝ = 0 →
      (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1 '' D = D →
      (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1 '' Dplus = Dplus ∧
      (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1 '' Dminus = Dminus) := by
  intro τ Dplus Dminus
  change (σ (D ∩ openHemisphere n_G)).toReal = (σ D).toReal / 2 at hbis
  change L ^ 2 = 4 * Real.pi * (σ D).toReal - (σ D).toReal ^ 2 at heq
  have hnG_ne : n_G ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnG; norm_num at hnG
  have hA_pos : 0 < (σ D).toReal :=
    ENNReal.toReal_pos (σ_pos_of_isOpen_nonempty hopen ⟨O, hOD⟩).ne' (σ_ne_top D)
  have hbis_neg : (σ (D ∩ openHemisphere (-n_G))).toReal = (σ D).toReal / 2 := by
    linarith [σ_split_hemispheres_toReal hopen.measurableSet hnG_ne]
  have hne_half : ∀ s : Set S2, (σ s).toReal = (σ D).toReal / 2 → s.Nonempty := fun s hs ↦ by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, measure_empty, ENNReal.toReal_zero] at hs; linarith
  have hpos_ne : (D ∩ openHemisphere n_G).Nonempty := hne_half _ hbis
  have hneg_ne : (D ∩ openHemisphere (-n_G)).Nonempty := hne_half _ hbis_neg
  have hτ_inv : ∀ x : S2, τ (τ x) = x := fun x ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_involutive n_G x.1)
  have hτ_fix : ∀ x : S2, ⟪x.1, n_G⟫ = 0 → τ x = x := fun x hx ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact hx))
  have hDminus_eq : Dminus = (D ∩ openHemisphere (-n_G)) ∪ (D ∩ {x | ⟪x.1, -n_G⟫ = 0}) ∪
      ((Submodule.reflection (ℝ ∙ (-n_G))ᗮ).sphereEquiv 1) '' (D ∩ openHemisphere (-n_G)) := by
    dsimp only [Dminus, τ]; rw [refl_neg]; congr 2; ext x; simp [inner_neg_right]
  have hsym_aux : ∀ (H : Set S2), τ '' ((D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H)) =
      (D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H) := fun H ↦ by
    ext x; refine ⟨?_, fun hx ↦ ⟨τ x, ?_, hτ_inv x⟩⟩
    · rintro ⟨y, (⟨hyD, hyH⟩ | ⟨hyD, hyn⟩) | ⟨z, hz, rfl⟩, rfl⟩
      · exact Or.inr ⟨y, ⟨hyD, hyH⟩, rfl⟩
      · rw [hτ_fix y hyn]; exact Or.inl (Or.inr ⟨hyD, hyn⟩)
      · rw [hτ_inv z]; exact Or.inl (Or.inl hz)
    · rcases hx with (⟨hxD, hxH⟩ | ⟨hxD, hxn⟩) | ⟨z, hz, rfl⟩
      · exact Or.inr ⟨x, ⟨hxD, hxH⟩, rfl⟩
      · rw [hτ_fix x hxn]; exact Or.inl (Or.inr ⟨hxD, hxn⟩)
      · rw [hτ_inv z]; exact Or.inl (Or.inl hz)
  have hDplus_area := area_reflection_doubling hopen hnG hbis
  have hDminus_area : (σ Dminus).toReal = (σ D).toReal := by
    rw [hDminus_eq]; exact area_reflection_doubling hopen (by rwa [norm_neg]) hbis_neg
  obtain ⟨P, Q, hP_fr, hQ_fr, hPnG, hQnG, hPQ_ne, _, _, _, hfr_G⟩ :=
    convex_chord_inter_greatCircle hopen hcl hconv hDint hnG_ne hOD hOnG
  obtain ⟨η₁, hη₁0, hη₁mid, hη₁L, hinj₁, hlip₁, _, hpos1, hneg2, hcov_pos, hcov_neg⟩ :=
    exists_oriented_bisecting_frontier_arc hopen hcl hconv hDint hL hclosed hinj hlip hfr hnG hOD
      hOnG hbis hbis_neg hpos_ne hneg_ne heq hP_fr hQ_fr hPnG hQnG hPQ_ne hfr_G
  have hfr_G_neg : frontier D ∩ {x | ⟪x.1, -n_G⟫ = 0} = {η₁ (L / 2), η₁ L} := by
    have : {x : S2 | ⟪x.1, -n_G⟫ = 0} = {x : S2 | ⟪x.1, n_G⟫ = 0} := by
      ext x; simp [inner_neg_right]
    rw [this, hfr_G, hη₁mid, hη₁L, pair_comm]
  have h1 := double_arc_lipschitz hL hinj₁ hlip₁ hopen hcl hconv hDint hnG (half_pos hL)
    (le_refl 0) (by linarith) (by rw [hη₁0, hη₁mid]; exact hPQ_ne) (by rw [hη₁0]; exact hPnG)
    (by rw [hη₁mid]; exact hQnG) hpos1 hcov_pos (by rw [hη₁0, hη₁mid]; exact hfr_G) hpos_ne
    hDplus_area heq
  have h2 := double_arc_lipschitz hL hinj₁ hlip₁ hopen hcl hconv hDint
    (by rwa [norm_neg] : ‖-n_G‖ = 1) (by linarith : L / 2 < L) (by linarith) (le_refl L)
    (by rw [hη₁mid, hη₁L]; exact hPQ_ne.symm)
    (by rw [hη₁mid, inner_neg_right, hQnG, neg_zero])
    (by rw [hη₁L, inner_neg_right, hPnG, neg_zero])
    (fun s hs ↦ by rw [inner_neg_right]; linarith [hneg2 s hs]) hcov_neg hfr_G_neg hneg_ne
    (by rwa [← hDminus_eq]) heq
  rw [show 2 * (L / 2 - 0) = L by ring] at h1
  dsimp only at h2
  rw [show 2 * (L - L / 2) = L by ring, ← hDminus_eq] at h2
  refine ⟨isOpen_reflection_doubling hopen hnG,
    isConnected_reflection_doubling hopen hcl hconv hDint hOD hOnG, hsym_aux _, hDplus_area,
    ⟨_, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩,
    by rw [hDminus_eq]; exact isOpen_reflection_doubling hopen (by rwa [norm_neg]),
    by
      rw [hDminus_eq]
      exact isConnected_reflection_doubling hopen hcl hconv hDint hOD
        (by simp [inner_neg_right, hOnG]),
    hsym_aux _, hDminus_area, ⟨_, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩, ?_⟩
  intro n₁ hn₁G hsym₁
  let τ₁ := (Submodule.reflection (ℝ ∙ n₁)ᗮ).sphereEquiv 1
  have hτ₁_nG : Submodule.reflection (ℝ ∙ n₁)ᗮ n_G = n_G := refl_eq_self_of_inner_eq_zero hn₁G
  have hτ₁_inner : ∀ x : S2, ⟪(τ₁ x).1, n_G⟫ = ⟪x.1, n_G⟫ := fun x ↦ by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← inner_refl_right, hτ₁_nG]
  have hcomm : ∀ x : S2, τ₁ (τ x) = τ (τ₁ x) := fun x ↦ Subtype.ext (by
    simp only [τ₁, τ, LinearIsometryEquiv.coe_sphereEquiv_apply,
      refl_apply_of_norm_eq_one hnG, map_sub, map_smul, hτ₁_nG]
    rw [inner_refl_right, hτ₁_nG])
  have hτ₁_inv : ∀ x : S2, τ₁ (τ₁ x) = x := fun x ↦ Subtype.ext (by
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, LinearIsometryEquiv.coe_sphereEquiv_apply]
    exact refl_involutive n₁ x.1)
  have hτ₁_D : ∀ x : S2, τ₁ x ∈ D ↔ x ∈ D := fun x ↦
    ⟨fun h ↦ hτ₁_inv x ▸ (hsym₁ ▸ mem_image_of_mem _ h), fun h ↦ hsym₁ ▸ mem_image_of_mem _ h⟩
  have hpres : ∀ (H : Set S2), (∀ x, τ₁ x ∈ H ↔ x ∈ H) →
      τ₁ '' ((D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H)) =
      (D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H) := fun H hH ↦ by
    have hiff : ∀ x, τ₁ x ∈ (D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H) ↔
        x ∈ (D ∩ H) ∪ (D ∩ {x | ⟪x.1, n_G⟫ = 0}) ∪ τ '' (D ∩ H) := fun x ↦ by
      simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_image, hτ₁_D, hH, hτ₁_inner]
      refine ⟨?_, ?_⟩
      · rintro ((h | h) | ⟨y, hy, hyx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨τ₁ y, ⟨(hτ₁_D y).mpr hy.1, (hH y).mpr hy.2⟩,
            by rw [← hcomm, hyx, hτ₁_inv]⟩
      · rintro ((h | h) | ⟨y, hy, hyx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr ⟨τ₁ y, ⟨(hτ₁_D y).mpr hy.1, (hH y).mpr hy.2⟩, by rw [← hcomm, hyx]⟩
    ext x
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ (hiff y).mpr hy, fun hx ↦ ⟨τ₁ x, (hiff x).mpr hx, hτ₁_inv x⟩⟩
  exact ⟨hpres _ fun x ↦ by simp [mem_openHemisphere, hτ₁_inner],
    hpres _ fun x ↦ by simp [mem_openHemisphere, inner_neg_right, hτ₁_inner]⟩

end PaperLib.InnerProductGeometry
