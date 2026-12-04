module

public import PaperLib.Geometry.Sphere.Girard
public import PaperLib.Geometry.Sphere.Slerp
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import PaperLib.Geometry.Sphere.Triangle
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Supporting Normals, Great-Circle Chords, and Area Bisection on the Unit Sphere

Geometric and measure-theoretic chord and bisection properties of open spherically convex domains
`D ⊆ S² ⊆ EuclideanSpace ℝ (Fin 3)` under standard Lean axioms: geodesic interpolation to closure
points, supporting normals and symmetric tangent positivity, great-circle chord splitting, and
existence of area-bisecting great circles through a point or orthogonal to a chord.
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

private lemma inner_self_s2 (x : S2) : ⟪(x : E3), (x : E3)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_coe_s2, one_pow]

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

private lemma σ_split_hemispheres {s : Set S2} (hs : MeasurableSet s) {n : E3} (hn : n ≠ 0) :
    σ (s ∩ openHemisphere n) + σ (s ∩ openHemisphere (-n)) = σ s := by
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

private lemma σ_split_hemispheres_toReal {s : Set S2} (hs : MeasurableSet s)
    {n : E3} (hn : n ≠ 0) :
    (σ (s ∩ openHemisphere n)).toReal + (σ (s ∩ openHemisphere (-n))).toReal = (σ s).toReal := by
  rw [← ENNReal.toReal_add (σ_ne_top _) (σ_ne_top _), σ_split_hemispheres hs hn]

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

private lemma eq_zero_of_inner_triple_eq_zero {A B C w : E3}
    (hli : LinearIndependent ℝ ![A, B, C]) (hA : ⟪w, A⟫ = 0) (hB : ⟪w, B⟫ = 0)
    (hC : ⟪w, C⟫ = 0) : w = 0 := by
  have htop : Submodule.span ℝ (range ![A, B, C]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hall : ∀ u ∈ Submodule.span ℝ (range ![A, B, C]), ⟪u, w⟫ = 0 := fun u hu ↦ by
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hu
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> [exact real_inner_comm A w ▸ hA; exact real_inner_comm B w ▸ hB;
      exact real_inner_comm C w ▸ hC]
  exact inner_self_eq_zero.mp (hall w (htop ▸ Submodule.mem_top))

private lemma orthonormal_repr_fin3 {u₁ u₂ u₃ : E3} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (h₃ : ‖u₃‖ = 1) (h12 : ⟪u₁, u₂⟫ = 0) (h13 : ⟪u₁, u₃⟫ = 0) (h23 : ⟪u₂, u₃⟫ = 0) (w : E3) :
    w = ⟪u₁, w⟫ • u₁ + ⟪u₂, w⟫ • u₂ + ⟪u₃, w⟫ • u₃ := by
  have hli : LinearIndependent ℝ ![u₁, u₂, u₃] := by
    rw [← EuclideanSpace.tripleProd_ne_zero_iff_linearIndependent]; intro h0
    have hsq := EuclideanSpace.tripleProd_sq_of_norm_one h₁ h₂ h₃
    rw [h0, h12, real_inner_comm u₁ u₃, h13, h23] at hsq; norm_num at hsq
  have h21 : ⟪u₂, u₁⟫ = 0 := real_inner_comm u₁ u₂ ▸ h12
  have h31 : ⟪u₃, u₁⟫ = 0 := real_inner_comm u₁ u₃ ▸ h13
  have h32 : ⟪u₃, u₂⟫ = 0 := real_inner_comm u₂ u₃ ▸ h23
  refine sub_eq_zero.mp (eq_zero_of_inner_triple_eq_zero hli ?_ ?_ ?_)
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h₁, one_pow, mul_one, h21, h31, mul_zero, add_zero, real_inner_comm u₁ w, sub_self]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h₂, one_pow, mul_one, h12, h32, mul_zero, zero_add, add_zero, real_inner_comm u₂ w, sub_self]
  · simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h₃, one_pow, mul_one, h13, h23, mul_zero, add_zero, zero_add, real_inner_comm u₃ w, sub_self]

private lemma eq_smul_of_orth_two {u₁ u₂ u₃ w : E3} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (hu₃ : u₃ ≠ 0) (h12 : ⟪u₁, u₂⟫ = 0) (h13 : ⟪u₁, u₃⟫ = 0) (h23 : ⟪u₂, u₃⟫ = 0)
    (hw1 : ⟪u₁, w⟫ = 0) (hw2 : ⟪u₂, w⟫ = 0) : w = (⟪w, u₃⟫ / ‖u₃‖ ^ 2) • u₃ := by
  let e₃ : E3 := ‖u₃‖⁻¹ • u₃
  have he₃ : ‖e₃‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₃)]
  have hrepr := orthonormal_repr_fin3 hu₁ hu₂ he₃ h12 (by simp [e₃, inner_smul_right, h13])
    (by simp [e₃, inner_smul_right, h23]) w
  rw [hw1, hw2, zero_smul, zero_smul, zero_add, zero_add] at hrepr
  conv_lhs => rw [hrepr]
  simp only [e₃, real_inner_smul_left, smul_smul]; rw [real_inner_comm w u₃]
  congr 1; field_simp [norm_ne_zero_iff.mpr hu₃]

private lemma exists_unit_orth (u : E3) : ∃ v : E3, ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  by_cases h0 : u.cross (EuclideanSpace.single 0 1) ≠ 0
  · refine ⟨‖u.cross (EuclideanSpace.single 0 1)‖⁻¹ • (u.cross (EuclideanSpace.single 0 1)),
      ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
    · rw [inner_smul_right, EuclideanSpace.inner_self_cross, mul_zero]
  · push Not at h0
    have hc := congrArg (fun w : E3 ↦ w 2) h0
    simp only [EuclideanSpace.cross_def, WithLp.ofLp_toLp, crossProduct, Matrix.vecCons,
      PiLp.zero_apply] at hc
    have hu1 : u.ofLp 1 = 0 := by
      have h00 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 0 = 1 := by simp
      have h01 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)).ofLp 1 = 0 := by simp
      simpa [h00, h01] using hc
    refine ⟨EuclideanSpace.single (1 : Fin 3) 1, by simp, ?_⟩
    rw [EuclideanSpace.inner_single_right]; simp [hu1]

/-! ### Part 1: Open Radial Cone, Supporting Normals, and Symmetric Tangent Positivity -/

private def closedRadialCone (K : Set S2) : Set E3 :=
  {w | ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ K, w = r • (x : E3)}

private def openRadialCone (D : Set S2) : Set E3 :=
  {w | ∃ r : ℝ, 0 < r ∧ ∃ x ∈ D, w = r • (x : E3)}

private lemma isOpen_openRadialCone {D : Set S2} (hopen : IsOpen D) :
    IsOpen (openRadialCone D) := by
  obtain ⟨U, hUopen, hDU⟩ := isOpen_induced_iff.mp hopen
  have heq : openRadialCone D = {w : E3 | w ≠ 0} ∩ (fun w : E3 ↦ ‖w‖⁻¹ • w) ⁻¹' U := by
    ext w; simp only [openRadialCone, mem_inter_iff, mem_ofPred_eq, mem_preimage]
    refine ⟨?_, fun ⟨hw0, hwU⟩ ↦ ?_⟩
    · rintro ⟨r, hr, x, hx, rfl⟩
      have hnorm : ‖r • (x : E3)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_coe_s2, mul_one]
      refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hnorm; linarith, ?_⟩
      rw [hnorm, inv_smul_smul₀ hr.ne']; rw [← hDU] at hx; exact hx
    · have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let x : S2 := ⟨‖w‖⁻¹ • w, by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']⟩
      exact ⟨‖w‖, hnw, x, by rw [← hDU]; exact hwU,
        by change w = ‖w‖ • (‖w‖⁻¹ • w); rw [smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]⟩
  rw [heq]
  exact ((continuous_norm.continuousOn.inv₀ fun w hw ↦ norm_ne_zero_iff.mpr hw).smul
    continuousOn_id).isOpen_inter_preimage isOpen_ne hUopen

private lemma add_mem_openRadialCone_of_mem_closedRadialCone
    {D : Set S2} (hopen : IsOpen D) {v : S2} (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D))
    {w₁ w₂ : E3} (hw₁ : w₁ ∈ openRadialCone D) (hw₂ : w₂ ∈ closedRadialCone (closure D)) :
    w₁ + w₂ ∈ openRadialCone D := by
  obtain ⟨r₁, hr₁, x₁, hx₁, rfl⟩ := hw₁; obtain ⟨r₂, hr₂, x₂, hx₂, rfl⟩ := hw₂
  set w₀ : E3 := r₁ • (x₁ : E3) + r₂ • (x₂ : E3)
  have hpos_v : 0 < ⟪w₀, (v : E3)⟫ := by
    dsimp only [w₀]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mem_openHemisphere.mp (hcl (subset_closure hx₁)), mem_openHemisphere.mp (hcl hx₂)]
  have hnw₀ : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦ by
    rw [h0, inner_zero_left] at hpos_v; exact lt_irrefl 0 hpos_v
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openRadialCone hopen) (r₁ • (x₁ : E3))
    ⟨r₁, hr₁, x₁, hx₁, rfl⟩
  have hB_sub : ball w₀ ε ⊆ closedRadialCone (closure D) := fun y hy ↦ by
    have hz : y - r₂ • (x₂ : E3) ∈ ball (r₁ • (x₁ : E3)) ε := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rwa [show y - r₂ • (x₂ : E3) - r₁ • (x₁ : E3) = y - w₀ by dsimp only [w₀]; abel]
    obtain ⟨rz, hrz, xz, hxz, hzeq⟩ := hball hz
    rw [show y = (1 / 2 : ℝ) • ((2 : ℝ) • (y - r₂ • (x₂ : E3))) +
      (1 / 2 : ℝ) • ((2 : ℝ) • (r₂ • (x₂ : E3))) by rw [smul_smul, smul_smul]; norm_num]
    exact hconv ⟨2 * rz, by linarith, xz, subset_closure hxz, by rw [hzeq, smul_smul]⟩
      ⟨2 * r₂, by linarith, x₂, hx₂, by rw [smul_smul]⟩ (by norm_num) (by norm_num) (by norm_num)
  let u₀ : S2 := ⟨‖w₀‖⁻¹ • w₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw₀.ne']⟩
  have hball_u₀ : ball u₀ (ε / ‖w₀‖) ⊆ closure D := fun x hx ↦ by
    have hxB : ‖w₀‖ • (x : E3) ∈ ball w₀ ε := by
      rw [mem_ball, dist_eq_norm]
      have hxu : ‖(x : E3) - ‖w₀‖⁻¹ • w₀‖ < ε / ‖w₀‖ := by
        simpa [mem_ball, Subtype.dist_eq, dist_eq_norm, u₀] using hx
      have hmul : ‖w₀‖ • (x : E3) - w₀ = ‖w₀‖ • ((x : E3) - ‖w₀‖⁻¹ • w₀) := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hnw₀.ne', one_smul]
      rw [hmul, norm_smul, Real.norm_of_nonneg hnw₀.le]
      exact (lt_div_iff₀' hnw₀).mp hxu
    obtain ⟨z, hz0, s, hs, heq⟩ := hB_sub hxB
    have hzn : z = ‖w₀‖ := by
      have h1 := congrArg norm heq
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hnw₀.le, Real.norm_of_nonneg hz0,
        norm_coe_s2, norm_coe_s2, mul_one, mul_one] at h1; exact h1.symm
    subst hzn
    have hxs : (x : E3) = (s : E3) := by
      have h1 := congrArg (‖w₀‖⁻¹ • ·) heq
      simpa [smul_smul, inv_mul_cancel₀ hnw₀.ne'] using h1
    exact Subtype.ext hxs ▸ hs
  have hu₀_D : u₀ ∈ D := by
    rw [hDint]; exact mem_interior.mpr ⟨ball u₀ (ε / ‖w₀‖), hball_u₀, isOpen_ball,
      mem_ball_self (div_pos hε hnw₀)⟩
  refine ⟨‖w₀‖, hnw₀, u₀, hu₀_D, ?_⟩
  change w₀ = ‖w₀‖ • (‖w₀‖⁻¹ • w₀); rw [smul_smul, mul_inv_cancel₀ hnw₀.ne', one_smul]

private lemma convex_openRadialCone {D : Set S2} (hopen : IsOpen D) {v : S2}
    (hcl : closure D ⊆ openHemisphere (v : E3))
    (hconv : Convex ℝ (closedRadialCone (closure D))) (hDint : D = interior (closure D)) :
    Convex ℝ (openRadialCone D) := fun _ hw₁ _ hw₂ a b ha hb hab ↦ by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hw₂
  · obtain ⟨r₁, hr₁, x₁, hx₁, rfl⟩ := hw₁; obtain ⟨r₂, hr₂, x₂, hx₂, rfl⟩ := hw₂
    exact add_mem_openRadialCone_of_mem_closedRadialCone hopen hcl hconv hDint
      ⟨a * r₁, mul_pos ha_pos hr₁, x₁, hx₁, by rw [smul_smul]⟩
      ⟨b * r₂, mul_nonneg hb hr₂.le, x₂, subset_closure hx₂, by rw [smul_smul]⟩

/-- For an open spherically convex domain `D ⊆ S²` whose closure is contained in an open hemisphere
with `D = interior (closure D)`, the geodesic interpolation from any interior point `x ∈ D` to any
closure point `y ∈ closure D` stays in `D` for all parameters `0 ≤ t < 1`. -/
theorem slerp_mem_of_mem_of_mem_closure_convex_radialCone
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hx : x ∈ D) (hy : y ∈ closure D) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Metric.slerp x y t ∈ D := by
  have hxy_ne : x ≠ -y := ne_neg_of_inner_pos
    (mem_openHemisphere.mp (hcl (subset_closure hx))) (mem_openHemisphere.mp (hcl hy))
  rcases eq_or_lt_of_le ht0 with rfl | _; · rwa [slerp_zero]
  by_cases hxy : x = y; · subst hxy; rwa [slerp_self]
  set θ : ℝ := Real.arccos ⟪(x : E3), (y : E3)⟫
  have hθ_mem := arccos_inner_mem_Ico_of_ne_neg hxy_ne
  have hθ_pos : 0 < θ :=
    lt_of_le_of_ne hθ_mem.1 (Ne.symm (mt (arccos_inner_eq_zero_iff x y).mp hxy))
  have hc0 : 0 < slerpCoeff₀ θ t := by
    rw [slerpCoeff₀_eq_sin_div hθ_pos.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos (sub_pos.mpr ht1) hθ_pos)
      (by nlinarith [hθ_mem.2])) (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_mem.2)
  obtain ⟨r, hr, z, hz, heq⟩ := add_mem_openRadialCone_of_mem_closedRadialCone hopen hcl hconv hDint
    ⟨slerpCoeff₀ θ t, hc0, x, hx, rfl⟩
    ⟨slerpCoeff₁ θ t, slerpCoeff₁_nonneg hθ_mem ⟨ht0, ht1.le⟩, y, hy, rfl⟩
  rw [← coe_slerp_of_ne_neg hxy_ne] at heq
  have hr1 : r = 1 := by
    have h1 := congrArg norm heq
    rw [norm_coe_s2, norm_smul, Real.norm_of_nonneg hr.le, norm_coe_s2, mul_one] at h1
    exact h1.symm
  subst hr1; exact Subtype.ext (by simpa using heq) ▸ hz

/-- Every frontier point of a nonempty open spherically convex domain `D ⊆ S²` whose closure is
contained in an open hemisphere admits a nonzero supporting normal `n` with `⟪P, n⟫ = 0`,
`⟪x, n⟫ > 0` on `D`, and `⟪x, n⟫ ≥ 0` on `closure D`. -/
theorem exists_supporting_normal_of_convex_radialCone
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (hne : D.Nonempty)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {P : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P ∈ frontier D) :
    ∃ n : EuclideanSpace ℝ (Fin 3),
      n ≠ 0 ∧ ⟪(P : EuclideanSpace ℝ (Fin 3)), n⟫_ℝ = 0 ∧
      (∀ x ∈ D, 0 < ⟪(x : EuclideanSpace ℝ (Fin 3)), n⟫_ℝ) ∧
      (∀ x ∈ closure D, 0 ≤ ⟪(x : EuclideanSpace ℝ (Fin 3)), n⟫_ℝ) := by
  have hP_notD : P ∉ D := by have h := hP.2; rwa [hopen.interior_eq] at h
  have hP_notCone : (P : E3) ∉ openRadialCone D := by
    rintro ⟨r, hr, x, hx, heq⟩
    have hr1 : r = 1 := by
      have h1 := congrArg norm heq
      rw [norm_coe_s2, norm_smul, Real.norm_of_nonneg hr.le, norm_coe_s2, mul_one] at h1
      exact h1.symm
    subst hr1; exact hP_notD (Subtype.ext (by simpa using heq) ▸ hx)
  obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open
    (convex_openRadialCone hopen hcl hconv hDint) (isOpen_openRadialCone hopen) hP_notCone
  let n : E3 := (InnerProductSpace.toDual ℝ E3).symm f
  have hfn : ∀ w : E3, f w = ⟪w, n⟫ := fun w ↦ by
    rw [real_inner_comm]
    exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := E3) (y := f) (x := w)).symm
  have hsep : ∀ r : ℝ, 0 < r → ∀ x ∈ D, ⟪(P : E3), n⟫ < r * ⟪(x : E3), n⟫ := fun r hr x hx ↦ by
    have h := hf (r • (x : E3)) ⟨r, hr, x, hx, rfl⟩
    rwa [hfn, hfn, real_inner_smul_left] at h
  have hnn_D : ∀ x ∈ D, 0 ≤ ⟪(x : E3), n⟫ := fun x hx ↦ by
    by_contra hlt; push Not at hlt
    set r : ℝ := max 1 ((⟪(P : E3), n⟫ - 1) / ⟪(x : E3), n⟫)
    have h1 := hsep r (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) x hx
    have h3 : r * ⟪(x : E3), n⟫ ≤ ⟪(P : E3), n⟫ - 1 := by
      have := mul_le_mul_of_nonpos_right
        (le_max_right 1 ((⟪(P : E3), n⟫ - 1) / ⟪(x : E3), n⟫)) hlt.le
      rwa [div_mul_cancel₀ _ hlt.ne] at this
    linarith
  have hnn_cl : ∀ x ∈ closure D, 0 ≤ ⟪(x : E3), n⟫ :=
    closure_minimal (s := D) (t := {x : S2 | 0 ≤ ⟪(x : E3), n⟫}) hnn_D
      (isClosed_le continuous_const (continuous_subtype_val.inner continuous_const))
  have hP_le : ⟪(P : E3), n⟫ ≤ 0 := by
    obtain ⟨x₀, hx₀⟩ := hne; by_contra hgt; push Not at hgt
    have hden : 0 < 2 * (⟪(x₀ : E3), n⟫ + 1) := by linarith [hnn_D x₀ hx₀]
    set r : ℝ := ⟪(P : E3), n⟫ / (2 * (⟪(x₀ : E3), n⟫ + 1))
    have h1 := hsep r (div_pos hgt hden) x₀ hx₀
    have h2 : r * ⟪(x₀ : E3), n⟫ ≤ ⟪(P : E3), n⟫ / 2 := by
      dsimp only [r]; rw [div_mul_eq_mul_div, div_le_div_iff₀ hden two_pos]
      nlinarith [hnn_D x₀ hx₀]
    linarith
  have hP_eq : ⟪(P : E3), n⟫ = 0 := le_antisymm hP_le (hnn_cl P hP.1)
  have hpos_D : ∀ x ∈ D, 0 < ⟪(x : E3), n⟫ := fun x hx ↦ by
    have h := hsep 1 zero_lt_one x hx; rwa [hP_eq, one_mul] at h
  refine ⟨n, fun h0 ↦ ?_, hP_eq, hpos_D, hnn_cl⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have := hpos_D x₀ hx₀; rw [h0, inner_zero_right] at this; exact lt_irrefl 0 this

/-- If an open spherically convex domain `D ⊆ S²` whose closure is contained in an open hemisphere
is symmetric across a great circle with unit normal `n_G`, and `P ≠ Q` are frontier points on that
great circle, then the inward great-circle tangent `Q - ⟪P, Q⟫ • P` at `P` has strictly positive
inner product on `D` and nonnegative inner product on `closure D`. -/
theorem symmetric_supporting_tangent
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {n_G : EuclideanSpace ℝ (Fin 3)} (hnG : ‖n_G‖ = 1)
    (hsym : (Submodule.reflection (ℝ ∙ n_G)ᗮ).sphereEquiv 1 '' D = D)
    (hpos : (D ∩ Metric.openHemisphere n_G).Nonempty)
    {P Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P ∈ frontier D) (hQ : Q ∈ frontier D)
    (hPnG : ⟪P.1, n_G⟫_ℝ = 0) (hQnG : ⟪Q.1, n_G⟫_ℝ = 0) (hPQ : P ≠ Q) :
    let v_P : EuclideanSpace ℝ (Fin 3) := Q.1 - ⟪P.1, Q.1⟫_ℝ • P.1
    ⟪P.1, v_P⟫_ℝ = 0 ∧ ⟪n_G, v_P⟫_ℝ = 0 ∧ 0 < ⟪Q.1, v_P⟫_ℝ ∧
    (∀ x ∈ D, 0 < ⟪x.1, v_P⟫_ℝ) ∧ (∀ x ∈ closure D, 0 ≤ ⟪x.1, v_P⟫_ℝ) := by
  intro v_P
  have hne : D.Nonempty := hpos.mono inter_subset_left
  obtain ⟨m, _, hmP, hmD, hmcl⟩ :=
    exists_supporting_normal_of_convex_radialCone hopen hne hcl hconv hDint hP
  let τ := Submodule.reflection (ℝ ∙ n_G)ᗮ; let w : E3 := m + τ m
  have hPvP : ⟪P.1, v_P⟫ = 0 := by
    dsimp only [v_P]; rw [inner_sub_right, inner_smul_right, inner_self_s2, mul_one, sub_self]
  have hnGvP : ⟪n_G, v_P⟫ = 0 := by
    dsimp only [v_P]; rw [inner_sub_right, inner_smul_right, real_inner_comm Q.1 n_G, hQnG,
      real_inner_comm P.1 n_G, hPnG, mul_zero, sub_zero]
  have hPQn : P ≠ -Q := ne_neg_of_inner_pos (mem_openHemisphere.mp (hcl hP.1))
    (mem_openHemisphere.mp (hcl hQ.1))
  have hPQ_lt : ⟪P.1, Q.1⟫ < 1 := lt_of_le_of_ne (inner_unitSphere_mem_Icc P Q).2
    (mt (inner_unitSphere_eq_one_iff P Q).mp hPQ)
  have hPQ_gt : -1 < ⟪P.1, Q.1⟫ := lt_of_le_of_ne (inner_unitSphere_mem_Icc P Q).1
    (Ne.symm (mt (inner_unitSphere_eq_neg_one_iff P Q).mp hPQn))
  have hQvP : 0 < ⟪Q.1, v_P⟫ := by
    dsimp only [v_P]; rw [inner_sub_right, inner_smul_right, inner_self_s2, real_inner_comm P.1 Q.1]
    nlinarith
  have hvP_ne : v_P ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hQvP; exact lt_irrefl 0 hQvP
  have hτP : τ P.1 = P.1 := refl_eq_self_of_inner_eq_zero (by rw [real_inner_comm]; exact hPnG)
  have hPw : ⟪P.1, w⟫ = 0 := by
    dsimp only [w]; rw [inner_add_right, hmP, zero_add, inner_refl_right, hτP, hmP]
  have hnGw : ⟪n_G, w⟫ = 0 := by
    dsimp only [w]; rw [inner_add_right, real_inner_comm (τ m) n_G, inner_refl_self_left hnG,
      real_inner_comm m n_G, add_neg_cancel]
  have hw_eq : w = (⟪w, v_P⟫ / ‖v_P‖ ^ 2) • v_P :=
    eq_smul_of_orth_two (norm_coe_s2 P) hnG hvP_ne hPnG hPvP hnGvP hPw hnGw
  have hsym_cl : τ.sphereEquiv 1 '' closure D = closure D := by
    rw [sphereEquiv_eq_homeo, (τ.sphereHomeomorph 1).image_closure, ← sphereEquiv_eq_homeo, hsym]
  have hwD : ∀ x ∈ D, 0 < ⟪x.1, w⟫ := fun x hx ↦ by
    have h2 := hmD (τ.sphereEquiv 1 x) (hsym ▸ mem_image_of_mem _ hx)
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← inner_refl_right] at h2
    dsimp only [w]; rw [inner_add_right]; exact add_pos (hmD x hx) h2
  have hwcl : ∀ x ∈ closure D, 0 ≤ ⟪x.1, w⟫ := fun x hx ↦ by
    have h2 := hmcl (τ.sphereEquiv 1 x) (hsym_cl ▸ mem_image_of_mem _ hx)
    rw [LinearIsometryEquiv.coe_sphereEquiv_apply, ← inner_refl_right] at h2
    dsimp only [w]; rw [inner_add_right]; exact add_nonneg (hmcl x hx) h2
  set c : ℝ := ⟪w, v_P⟫ / ‖v_P‖ ^ 2
  have hc_ne : c ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := hne; intro hc0
    have h1 := hwD x₀ hx₀
    rw [hw_eq, hc0, zero_smul, inner_zero_right] at h1; exact lt_irrefl 0 h1
  have hc_pos : 0 < c := lt_of_le_of_ne
    (nonneg_of_mul_nonneg_left (by have h := hwcl Q hQ.1; rwa [hw_eq, inner_smul_right] at h) hQvP)
    hc_ne.symm
  exact ⟨hPvP, hnGvP, hQvP,
    fun x hx ↦ pos_of_mul_pos_right (by have h := hwD x hx; rwa [hw_eq, inner_smul_right] at h)
      hc_pos.le,
    fun x hx ↦ nonneg_of_mul_nonneg_right
      (by have h := hwcl x hx; rwa [hw_eq, inner_smul_right] at h) hc_pos⟩

/-! ### Part 2: Convex Chord Splitting Along a Great Circle -/

private lemma slerp_greatCircle_eq (p q : S2) (hpq : ⟪(p : E3), (q : E3)⟫ = 0)
    {θ₁ θ₂ : ℝ} (hpos : 0 < θ₂ - θ₁) (hlt : θ₂ - θ₁ < Real.pi) (lam : ℝ) :
    slerp (TauCeti.greatCircle p q hpq θ₁) (TauCeti.greatCircle p q hpq θ₂) lam =
      TauCeti.greatCircle p q hpq ((1 - lam) * θ₁ + lam * θ₂) := by
  let P := TauCeti.greatCircle p q hpq θ₁; let Q := TauCeti.greatCircle p q hpq θ₂
  have harccos : Real.arccos ⟪(P : E3), (Q : E3)⟫ = θ₂ - θ₁ := by
    rw [TauCeti.inner_greatCircle, ← Real.cos_neg, show -(θ₁ - θ₂) = θ₂ - θ₁ by ring,
      Real.arccos_cos hpos.le hlt.le]
  have hPQ_ne : P ≠ Q := fun h ↦ by
    have h0 := (arccos_inner_eq_zero_iff P Q).mpr h; rw [harccos] at h0; linarith
  have hPQ_neg : P ≠ -Q := fun h ↦ by
    have hpi := (arccos_inner_eq_pi_iff P Q).mpr h; rw [harccos] at hpi; linarith
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne'
  apply Subtype.ext
  rw [coe_slerp_of_ne_of_ne_neg hPQ_ne hPQ_neg, harccos,
    TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply]
  set α : ℝ := (1 - lam) * (θ₂ - θ₁); set β : ℝ := lam * (θ₂ - θ₁)
  set θ : ℝ := (1 - lam) * θ₁ + lam * θ₂
  have hαβ : θ₂ - θ₁ = α + β := by dsimp only [α, β]; ring
  have hθ1 : θ₁ = θ - β := by dsimp only [θ, β]; ring
  have hθ2 : θ₂ = θ + α := by dsimp only [θ, α]; ring
  have hcos_id : Real.sin α / Real.sin (θ₂ - θ₁) * Real.cos θ₁ +
      Real.sin β / Real.sin (θ₂ - θ₁) * Real.cos θ₂ = Real.cos θ := by
    field_simp [hsin_ne]
    rw [hαβ, hθ1, hθ2, Real.cos_sub θ β, Real.cos_add θ α, Real.sin_add α β]; ring
  have hsin_id : Real.sin α / Real.sin (θ₂ - θ₁) * Real.sin θ₁ +
      Real.sin β / Real.sin (θ₂ - θ₁) * Real.sin θ₂ = Real.sin θ := by
    field_simp [hsin_ne]
    rw [hαβ, hθ1, hθ2, Real.sin_sub θ β, Real.sin_add θ α, Real.sin_add α β]; ring
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  calc _ = (Real.sin α / Real.sin (θ₂ - θ₁) * Real.cos θ₁ +
          Real.sin β / Real.sin (θ₂ - θ₁) * Real.cos θ₂) • (p : E3) +
        (Real.sin α / Real.sin (θ₂ - θ₁) * Real.sin θ₁ +
          Real.sin β / Real.sin (θ₂ - θ₁) * Real.sin θ₂) • (q : E3) := by
          rw [add_smul, add_smul]; abel
    _ = Real.cos θ • (p : E3) + Real.sin θ • (q : E3) := by rw [hcos_id, hsin_id]

private lemma greatCircle_surj_equator {O e₁ : S2} {n_G : E3} (hnG : ‖n_G‖ = 1)
    (hOnG : ⟪(O : E3), n_G⟫ = 0) (he₁nG : ⟪(e₁ : E3), n_G⟫ = 0)
    (hOe₁ : ⟪(O : E3), (e₁ : E3)⟫ = 0) {x : S2} (hxnG : ⟪(x : E3), n_G⟫ = 0) :
    ∃ θ ∈ Ioc (-Real.pi) Real.pi, TauCeti.greatCircle O e₁ hOe₁ θ = x := by
  have hrepr := orthonormal_repr_fin3 (norm_coe_s2 O) (norm_coe_s2 e₁) hnG hOe₁ hOnG he₁nG x.1
  rw [real_inner_comm x.1 n_G, hxnG, zero_smul, add_zero] at hrepr
  set c : ℝ := ⟪O.1, x.1⟫; set s : ℝ := ⟪e₁.1, x.1⟫
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 := congrArg (fun w : E3 ↦ ‖w‖ ^ 2) hrepr
    rw [norm_coe_s2, one_pow, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
      inner_smul_right, hOe₁, mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs,
      Real.norm_eq_abs, norm_coe_s2, norm_coe_s2, mul_one, mul_one, sq_abs, sq_abs] at h1
    exact h1.symm
  let z : ℂ := ⟨c, s⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [z]; rw [show c * c + s * s = c ^ 2 + s ^ 2 by ring, hcs, Real.sqrt_one]
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, Subtype.ext ?_⟩
  rw [TauCeti.coe_greatCircle_apply, hrepr, Complex.cos_arg hz_ne, Complex.sin_arg z,
    hz_norm, div_one, div_one]

/-- A great circle through an interior point `O ∈ D` of an open spherically convex domain `D ⊆ S²`
whose closure is contained in an open hemisphere meets `closure D`, `D`, and `frontier D` in a
single closed slerp chord, its open interior, and its two distinct non-antipodal frontier
endpoints. -/
theorem convex_chord_inter_greatCircle
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hcl : closure D ⊆ Metric.openHemisphere (v : EuclideanSpace ℝ (Fin 3)))
    (hconv : Convex ℝ {w : EuclideanSpace ℝ (Fin 3) |
      ∃ r : ℝ, 0 ≤ r ∧ ∃ x ∈ closure D, w = r • (x : EuclideanSpace ℝ (Fin 3))})
    (hDint : D = interior (closure D))
    {n_G : EuclideanSpace ℝ (Fin 3)} (hnG : n_G ≠ 0)
    {O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hOD : O ∈ D) (hOnG : ⟪O.1, n_G⟫_ℝ = 0) :
    ∃ P Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      P ∈ frontier D ∧ Q ∈ frontier D ∧
      ⟪P.1, n_G⟫_ℝ = 0 ∧ ⟪Q.1, n_G⟫_ℝ = 0 ∧ P ≠ Q ∧ P ≠ -Q ∧
      closure D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0} = Metric.slerp P Q '' Set.Icc (0 : ℝ) 1 ∧
      D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0} = Metric.slerp P Q '' Set.Ioo (0 : ℝ) 1 ∧
      frontier D ∩ {x | ⟪x.1, n_G⟫_ℝ = 0} = {P, Q} := by
  let u_G : E3 := ‖n_G‖⁻¹ • n_G
  have huG_norm : ‖u_G‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnG)]
  have hOuG : ⟪O.1, u_G⟫ = 0 := by simp [u_G, inner_smul_right, hOnG]
  have heq_nG : ∀ x : E3, ⟪x, n_G⟫ = 0 ↔ ⟪x, u_G⟫ = 0 := fun x ↦ by
    simp only [u_G, inner_smul_right, mul_eq_zero, inv_eq_zero, norm_eq_zero, hnG, false_or]
  let e₁ : S2 := ⟨u_G.cross O.1, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖u_G.cross O.1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_cross, huG_norm, norm_coe_s2, real_inner_comm, hOuG]; norm_num
    nlinarith [norm_nonneg (u_G.cross O.1)])⟩
  have hOe₁ : ⟪O.1, e₁.1⟫ = 0 := EuclideanSpace.inner_cross_self u_G O.1
  have he₁uG : ⟪e₁.1, u_G⟫ = 0 :=
    real_inner_comm u_G e₁.1 ▸ EuclideanSpace.inner_self_cross u_G O.1
  let γ : ℝ → S2 := TauCeti.greatCircle O e₁ hOe₁
  have hγ_cont : Continuous γ := continuous_induced_rng.mpr (by
    change Continuous fun θ : ℝ ↦ (TauCeti.greatCircle O e₁ hOe₁ θ : E3)
    simp_rw [TauCeti.coe_greatCircle_apply]
    exact (Real.continuous_cos.smul continuous_const).add
      (Real.continuous_sin.smul continuous_const))
  have hγ0 : γ 0 = O := TauCeti.greatCircle_zero O e₁ hOe₁
  have hγ_nG : ∀ θ : ℝ, ⟪(γ θ).1, n_G⟫ = 0 := fun θ ↦ by
    rw [heq_nG, TauCeti.coe_greatCircle_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hOuG, he₁uG, mul_zero, mul_zero, add_zero]
  have hnegO_notcl : -O ∉ closure D := fun hmem ↦ by
    have h1 := mem_openHemisphere.mp (hcl (subset_closure hOD))
    have h2 := mem_openHemisphere.mp (hcl hmem)
    rw [show ((-O : S2) : E3) = -(O : E3) from rfl, inner_neg_left] at h2; linarith
  have hγ_pi : γ Real.pi = -O := by
    have := TauCeti.greatCircle_add_pi O e₁ hOe₁ 0
    rwa [zero_add, TauCeti.greatCircle_zero] at this
  have hγ_neg_pi : γ (-Real.pi) = -O := Subtype.ext (by
    rw [TauCeti.coe_greatCircle_apply, Real.cos_neg, Real.cos_pi, Real.sin_neg, Real.sin_pi]; simp)
  set S : Set ℝ := Icc (-Real.pi) Real.pi ∩ γ ⁻¹' closure D
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_closure.preimage hγ_cont)
  have hS_ba : BddAbove S := ⟨Real.pi, fun _ hx ↦ hx.1.2⟩
  have hS_bb : BddBelow S := ⟨-Real.pi, fun _ hx ↦ hx.1.1⟩
  have h0S : (0 : ℝ) ∈ S := ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
    by change γ 0 ∈ closure D; rw [hγ0]; exact subset_closure hOD⟩
  set θ₁ : ℝ := sInf S; set θ₂ : ℝ := sSup S
  have hθ₁_S : θ₁ ∈ S := hS_closed.csInf_mem ⟨0, h0S⟩ hS_bb
  have hθ₂_S : θ₂ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_ba
  have hθ₁_gt : -Real.pi < θ₁ :=
    lt_of_le_of_ne hθ₁_S.1.1 fun h ↦ hnegO_notcl (hγ_neg_pi ▸ h ▸ hθ₁_S.2)
  have hθ₂_lt : θ₂ < Real.pi :=
    lt_of_le_of_ne hθ₂_S.1.2 fun h ↦ hnegO_notcl (hγ_pi ▸ h ▸ hθ₂_S.2)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hopen.preimage hγ_cont) 0
    (by change γ 0 ∈ D; rwa [hγ0])
  have hθ₁_lt0 : θ₁ < 0 := by
    set t := -min (δ / 2) (Real.pi / 2)
    have ht0 : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ_pos) (half_pos Real.pi_pos))
    exact lt_of_le_of_lt (csInf_le hS_bb ⟨⟨by linarith [min_le_right (δ / 2) (Real.pi / 2)],
      by linarith [Real.pi_pos]⟩, subset_closure (hδ_ball (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht0, neg_neg]
        linarith [min_le_left (δ / 2) (Real.pi / 2)]))⟩) ht0
  have h0_lt_θ₂ : 0 < θ₂ := by
    set t := min (δ / 2) (Real.pi / 2)
    have ht0 : 0 < t := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
    exact lt_of_lt_of_le ht0 (le_csSup hS_ba ⟨⟨by linarith [Real.pi_pos],
      by linarith [min_le_right (δ / 2) (Real.pi / 2)]⟩, subset_closure (hδ_ball (by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]
        linarith [min_le_left (δ / 2) (Real.pi / 2)]))⟩)
  have hdiff_lt_pi : θ₂ - θ₁ < Real.pi := by
    have hsin1 : 0 < Real.sin (-θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hsin2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi h0_lt_θ₂ hθ₂_lt
    have hvec : Real.sin θ₂ • (γ θ₁ : E3) + Real.sin (-θ₁) • (γ θ₂ : E3) =
        Real.sin (θ₂ - θ₁) • O.1 := by
      rw [TauCeti.coe_greatCircle_apply, TauCeti.coe_greatCircle_apply, Real.sin_neg, Real.sin_sub]
      module
    have hpos_lhs : 0 < ⟪Real.sin θ₂ • (γ θ₁ : E3) + Real.sin (-θ₁) • (γ θ₂ : E3), v.1⟫ := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith [mem_openHemisphere.mp (hcl hθ₁_S.2), mem_openHemisphere.mp (hcl hθ₂_S.2)]
    rw [hvec, real_inner_smul_left] at hpos_lhs
    have hsin_diff : 0 < Real.sin (θ₂ - θ₁) :=
      pos_of_mul_pos_left hpos_lhs (mem_openHemisphere.mp (hcl (subset_closure hOD))).le
    by_contra hge; push Not at hge
    have hle0 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ₂ - θ₁ - Real.pi by linarith)
      (show θ₂ - θ₁ - Real.pi ≤ Real.pi by linarith)
    rw [Real.sin_sub_pi] at hle0; linarith
  let P : S2 := γ θ₁; let Q : S2 := γ θ₂
  have hIoo_sub_D : ∀ θ ∈ Ioo θ₁ θ₂, γ θ ∈ D := fun θ hθ ↦ by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hlam : (0 - θ) / (0 - θ₁) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hθ.1])⟩
      have heq := slerp_greatCircle_eq O e₁ hOe₁ (θ₁ := θ₁) (θ₂ := 0) (by linarith) (by linarith)
        (1 - (0 - θ) / (0 - θ₁))
      have harg : (1 - (1 - (0 - θ) / (0 - θ₁))) * θ₁ + (1 - (0 - θ) / (0 - θ₁)) * 0 = θ := by
        field_simp [hθ₁_lt0.ne]; ring
      rw [harg, TauCeti.greatCircle_zero] at heq
      change TauCeti.greatCircle O e₁ hOe₁ θ ∈ D; rw [← heq]
      rw [slerp_symm (ne_neg_of_inner_pos (mem_openHemisphere.mp (hcl hθ₁_S.2))
        (mem_openHemisphere.mp (hcl (subset_closure hOD))))]
      exact slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint hOD hθ₁_S.2
        hlam.1.le hlam.2
    · rw [hγ0]; exact hOD
    · have hlam : θ / θ₂ ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hgt h0_lt_θ₂, (div_lt_one h0_lt_θ₂).mpr hθ.2⟩
      have heq := slerp_greatCircle_eq O e₁ hOe₁ (θ₁ := 0) (θ₂ := θ₂) (by linarith) (by linarith)
        (θ / θ₂)
      have harg : (1 - θ / θ₂) * 0 + θ / θ₂ * θ₂ = θ := by
        rw [mul_zero, zero_add]; exact div_mul_cancel₀ θ h0_lt_θ₂.ne'
      rw [harg, TauCeti.greatCircle_zero] at heq
      change TauCeti.greatCircle O e₁ hOe₁ θ ∈ D; rw [← heq]
      exact slerp_mem_of_mem_of_mem_closure_convex_radialCone hopen hcl hconv hDint hOD hθ₂_S.2
        hlam.1.le hlam.2
  have hP_notD : P ∉ D := fun hPD ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hγ_cont) θ₁ hPD
    set t := max (-Real.pi) (θ₁ - ε / 2); have ht_lt : t < θ₁ := max_lt hθ₁_gt (by linarith)
    exact not_lt.mpr (csInf_le hS_bb ⟨⟨le_max_left _ _, by linarith [hθ₂_lt]⟩, subset_closure
      (hball (by rw [mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt)]
                 linarith [le_max_right (-Real.pi) (θ₁ - ε / 2)]))⟩) ht_lt
  have hQ_notD : Q ∉ D := fun hQD ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hopen.preimage hγ_cont) θ₂ hQD
    set t := min Real.pi (θ₂ + ε / 2); have ht_gt : θ₂ < t := lt_min hθ₂_lt (by linarith)
    exact not_lt.mpr (le_csSup hS_ba ⟨⟨by linarith [hθ₁_gt], min_le_left _ _⟩, subset_closure
      (hball (by rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
                 linarith [min_le_right Real.pi (θ₂ + ε / 2)]))⟩) ht_gt
  have hPQ_ne : P ≠ Q := fun h ↦ by
    have h1 := (inner_unitSphere_eq_one_iff P Q).mpr h
    rw [TauCeti.inner_greatCircle, ← Real.cos_neg, show -(θ₁ - θ₂) = θ₂ - θ₁ by ring] at h1
    have h0 := Real.arccos_cos (by linarith : 0 ≤ θ₂ - θ₁) hdiff_lt_pi.le
    rw [h1, Real.arccos_one] at h0; linarith
  have hPQ_neg : P ≠ -Q := ne_neg_of_inner_pos
    (mem_openHemisphere.mp (hcl hθ₁_S.2)) (mem_openHemisphere.mp (hcl hθ₂_S.2))
  have hslerp_Icc : slerp P Q '' Icc (0 : ℝ) 1 = γ '' Icc θ₁ θ₂ := by
    ext x; refine ⟨fun ⟨lam, hlam, hx⟩ ↦ ?_, fun ⟨θ, hθ, hx⟩ ↦ ?_⟩
    · rw [← hx, slerp_greatCircle_eq O e₁ hOe₁ (by linarith) hdiff_lt_pi]
      exact ⟨(1 - lam) * θ₁ + lam * θ₂, ⟨by nlinarith [hlam.1, hlam.2],
        by nlinarith [hlam.1, hlam.2]⟩, rfl⟩
    · refine ⟨(θ - θ₁) / (θ₂ - θ₁), ⟨div_nonneg (by linarith [hθ.1]) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
      rw [← hx, slerp_greatCircle_eq O e₁ hOe₁ (by linarith) hdiff_lt_pi]
      congr 1; field_simp [(show θ₂ - θ₁ ≠ 0 by linarith)]; ring
  have hslerp_Ioo : slerp P Q '' Ioo (0 : ℝ) 1 = γ '' Ioo θ₁ θ₂ := by
    ext x; refine ⟨fun ⟨lam, hlam, hx⟩ ↦ ?_, fun ⟨θ, hθ, hx⟩ ↦ ?_⟩
    · rw [← hx, slerp_greatCircle_eq O e₁ hOe₁ (by linarith) hdiff_lt_pi]
      exact ⟨(1 - lam) * θ₁ + lam * θ₂, ⟨by nlinarith [hlam.1, hlam.2],
        by nlinarith [hlam.1, hlam.2]⟩, rfl⟩
    · refine ⟨(θ - θ₁) / (θ₂ - θ₁), ⟨div_pos (by linarith [hθ.1]) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith [hθ.2])⟩, ?_⟩
      rw [← hx, slerp_greatCircle_eq O e₁ hOe₁ (by linarith) hdiff_lt_pi]
      congr 1; field_simp [(show θ₂ - θ₁ ≠ 0 by linarith)]; ring
  have hcl_eq : closure D ∩ {x | ⟪x.1, n_G⟫ = 0} = slerp P Q '' Icc (0 : ℝ) 1 := by
    rw [hslerp_Icc]; ext x; refine ⟨fun ⟨hxcl, hxnG⟩ ↦ ?_, fun ⟨θ, hθ, hx⟩ ↦ ?_⟩
    · obtain ⟨θ, hθ, rfl⟩ :=
        greatCircle_surj_equator huG_norm hOuG he₁uG hOe₁ ((heq_nG _).mp hxnG)
      have hθS : θ ∈ S := ⟨⟨hθ.1.le, hθ.2⟩, hxcl⟩
      exact ⟨θ, ⟨csInf_le hS_bb hθS, le_csSup hS_ba hθS⟩, rfl⟩
    · subst hx; refine ⟨?_, hγ_nG θ⟩
      rcases eq_or_lt_of_le hθ.1 with rfl | h1; · exact hθ₁_S.2
      rcases eq_or_lt_of_le hθ.2 with rfl | h2; · exact hθ₂_S.2
      exact subset_closure (hIoo_sub_D θ ⟨h1, h2⟩)
  have hD_eq : D ∩ {x | ⟪x.1, n_G⟫ = 0} = slerp P Q '' Ioo (0 : ℝ) 1 := by
    rw [hslerp_Ioo]; ext x
    refine ⟨fun ⟨hxD, hxnG⟩ ↦ ?_, fun ⟨θ, hθ, hx⟩ ↦ hx ▸ ⟨hIoo_sub_D θ hθ, hγ_nG θ⟩⟩
    have hxcl : x ∈ γ '' Icc θ₁ θ₂ := by
      rw [← hslerp_Icc, ← hcl_eq]; exact ⟨subset_closure hxD, hxnG⟩
    obtain ⟨θ, hθ, rfl⟩ := hxcl
    exact ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun h ↦ hP_notD (by rw [← h] at hxD; exact hxD),
      lt_of_le_of_ne hθ.2 fun h ↦ hQ_notD (by rw [h] at hxD; exact hxD)⟩, rfl⟩
  have hfr_eq : frontier D ∩ {x | ⟪x.1, n_G⟫ = 0} = {P, Q} := by
    ext x
    simp only [mem_inter_iff, frontier, hopen.interior_eq, Set.mem_sdiff, mem_ofPred_eq,
      mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hxcl, hxD⟩, hxnG⟩ ↦ ?_, by rintro (rfl | rfl)
                                             · exact ⟨⟨hθ₁_S.2, hP_notD⟩, hγ_nG θ₁⟩
                                             · exact ⟨⟨hθ₂_S.2, hQ_notD⟩, hγ_nG θ₂⟩⟩
    have h1 : x ∈ γ '' Icc θ₁ θ₂ := by rw [← hslerp_Icc, ← hcl_eq]; exact ⟨hxcl, hxnG⟩
    obtain ⟨θ, hθ, rfl⟩ := h1
    by_cases h1 : θ = θ₁; · exact Or.inl (by rw [h1])
    by_cases h2 : θ = θ₂; · exact Or.inr (by rw [h2])
    exact False.elim (hxD (hIoo_sub_D θ
      ⟨lt_of_le_of_ne hθ.1 (Ne.symm h1), lt_of_le_of_ne hθ.2 h2⟩))
  exact ⟨P, Q, ⟨hθ₁_S.2, by rwa [hopen.interior_eq]⟩, ⟨hθ₂_S.2, by rwa [hopen.interior_eq]⟩,
    hγ_nG θ₁, hγ_nG θ₂, hPQ_ne, hPQ_neg, hcl_eq, hD_eq, hfr_eq⟩

/-! ### Part 3: Continuity of Hemisphere Area and Area-Bisecting Great Circles -/

private lemma continuous_toSphere_inter_openHemisphere {D : Set S2} (hD : MeasurableSet D)
    {n : ℝ → E3} (hn_cont : Continuous n) (hn_ne : ∀ t : ℝ, n t ≠ 0) :
    Continuous (fun t : ℝ ↦ (σ (D ∩ openHemisphere (n t))).toReal) := by
  refine SeqContinuous.continuous fun u t₀ hu ↦ ?_
  have hmeas : ∀ t, MeasurableSet (D ∩ openHemisphere (n t)) := fun t ↦
    hD.inter (isOpen_openHemisphere _).measurableSet
  have hrew : ∀ t, (σ (D ∩ openHemisphere (n t))).toReal =
      ∫ x : S2, (D ∩ openHemisphere (n t)).indicator (fun _ ↦ (1 : ℝ)) x ∂σ := fun t ↦ by
    rw [integral_indicator_const (1 : ℝ) (hmeas t), smul_eq_mul, mul_one, Measure.real_def]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun _ : S2 ↦ (1 : ℝ))
    (fun k ↦ aestronglyMeasurable_const.indicator (hmeas (u k))) (integrable_const (1 : ℝ))
    (fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ D ∩ openHemisphere (n (u k))
      · rw [indicator_of_mem hx]; norm_num
      · rw [indicator_of_notMem hx]; norm_num) ?_
  have hnull : ∀ᵐ (x : S2) ∂σ, ⟪(x : E3), n t₀⟫ ≠ 0 := by
    rw [ae_iff]
    change (volume : Measure E3).toSphere {x : S2 | ¬⟪(x : E3), n t₀⟫ ≠ 0} = 0
    simpa only [not_not] using toSphere_volume_greatCircle_eq_zero (hn_ne t₀)
  filter_upwards [hnull] with x hx
  have htend : Tendsto (fun k ↦ ⟪(x : E3), n (u k)⟫) atTop (𝓝 ⟪(x : E3), n t₀⟫) :=
    ((continuous_const.inner hn_cont).continuousAt.tendsto).comp hu
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend.eventually (gt_mem_nhds hlt)] with k hk
    have hnot1 : x ∉ D ∩ openHemisphere (n t₀) :=
      fun h ↦ not_lt.mpr hlt.le (mem_openHemisphere.mp h.2)
    have hnot2 : x ∉ D ∩ openHemisphere (n (u k)) :=
      fun h ↦ not_lt.mpr hk.le (mem_openHemisphere.mp h.2)
    rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [htend.eventually (lt_mem_nhds hgt)] with k hk
    by_cases hxD : x ∈ D
    · have hmem1 : x ∈ D ∩ openHemisphere (n t₀) := ⟨hxD, mem_openHemisphere.mpr hgt⟩
      have hmem2 : x ∈ D ∩ openHemisphere (n (u k)) := ⟨hxD, mem_openHemisphere.mpr hk⟩
      rw [indicator_of_mem hmem1, indicator_of_mem hmem2]
    · have hnot1 : x ∉ D ∩ openHemisphere (n t₀) := fun h ↦ hxD h.1
      have hnot2 : x ∉ D ∩ openHemisphere (n (u k)) := fun h ↦ hxD h.1
      rw [indicator_of_notMem hnot1, indicator_of_notMem hnot2]

/-- Through every point `O ∈ S²`, there exists a great circle that bisects the surface area of any
open set `D ⊆ S²`. -/
theorem exists_area_bisecting_greatCircle_through
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D) (O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ n : EuclideanSpace ℝ (Fin 3),
      ‖n‖ = 1 ∧ ⟪O.1, n⟫_ℝ = 0 ∧
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (D ∩ Metric.openHemisphere n) =
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (D ∩ Metric.openHemisphere (-n)) ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (D ∩ Metric.openHemisphere n)).toReal =
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          D).toReal / 2 := by
  obtain ⟨e₁, he₁_norm, hOe₁⟩ := exists_unit_orth O.1
  let e₂ : E3 := O.1.cross e₁
  have he₂_norm : ‖e₂‖ = 1 := by
    have hsq : ‖e₂‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_cross, norm_coe_s2, he₁_norm, hOe₁]; norm_num
    nlinarith [norm_nonneg e₂]
  have hOe₂ : ⟪O.1, e₂⟫ = 0 := EuclideanSpace.inner_self_cross O.1 e₁
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := EuclideanSpace.inner_cross_self O.1 e₁
  let n : ℝ → E3 := fun θ ↦ Real.cos θ • e₁ + Real.sin θ • e₂
  have hn_norm : ∀ θ, ‖n θ‖ = 1 := fun θ ↦ by
    have hsq : ‖n θ‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right, he₁₂,
        mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, he₁_norm,
        he₂_norm, mul_one, mul_one, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (n θ)]
  have hn_ne : ∀ θ, n θ ≠ 0 := fun θ h0 ↦ by
    have := hn_norm θ; rw [h0, norm_zero] at this; norm_num at this
  have hn_O : ∀ θ, ⟪O.1, n θ⟫ = 0 := fun θ ↦ by
    simp [n, inner_add_right, inner_smul_right, hOe₁, hOe₂]
  let f : ℝ → ℝ := fun θ ↦ (σ (D ∩ openHemisphere (n θ))).toReal
  have hf_cont : Continuous f := continuous_toSphere_inter_openHemisphere hopen.measurableSet
    ((Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const))
    hn_ne
  have hf_pi : f Real.pi = (σ D).toReal - f 0 := by
    have hneg : n Real.pi = -n 0 := by simp [n]
    have hsum := σ_split_hemispheres_toReal hopen.measurableSet (hn_ne 0)
    dsimp only [f]; rw [hneg]; linarith
  have hθ_ex : ∃ θ ∈ Icc (0 : ℝ) Real.pi, f θ = (σ D).toReal / 2 := by
    rcases le_total (f 0) (f Real.pi) with h | h
    · exact intermediate_value_Icc Real.pi_pos.le hf_cont.continuousOn
        (show (σ D).toReal / 2 ∈ Icc (f 0) (f Real.pi) by exact ⟨by linarith, by linarith⟩)
    · exact intermediate_value_Icc' Real.pi_pos.le hf_cont.continuousOn
        (show (σ D).toReal / 2 ∈ Icc (f Real.pi) (f 0) by exact ⟨by linarith, by linarith⟩)
  obtain ⟨θ, _, hθ⟩ := hθ_ex
  have hsum := σ_split_hemispheres_toReal hopen.measurableSet (hn_ne θ)
  have hneg_eq : (σ (D ∩ openHemisphere (-n θ))).toReal = (σ D).toReal / 2 := by linarith
  have henn : σ (D ∩ openHemisphere (n θ)) = σ (D ∩ openHemisphere (-n θ)) := by
    rw [← ENNReal.toReal_eq_toReal_iff' (σ_ne_top _) (σ_ne_top _)]; exact hθ.trans hneg_eq.symm
  exact ⟨n θ, hn_norm θ, hn_O θ, henn, hθ⟩

/-- Given an open nonempty domain `D ⊆ S²` containing an open great-circle chord `(P, Q)` on
`{⟪·, n₁⟫ = 0}` with strictly positive inward tangents at `P` and `Q`, there exists an orthogonal
great circle `{⟪·, n₂⟫ = 0}` bisecting the area of `D` and meeting the chord at an interior point
`O ∈ D`. -/
theorem exists_perp_area_bisecting_greatCircle
    {D : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hopen : IsOpen D)
    {n₁ : EuclideanSpace ℝ (Fin 3)}
    {P Q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hPn₁ : ⟪P.1, n₁⟫_ℝ = 0) (hQn₁ : ⟪Q.1, n₁⟫_ℝ = 0)
    (hPQ : P ≠ Q) (hPQn : P ≠ -Q)
    (hchord : Metric.slerp P Q '' Set.Ioo (0 : ℝ) 1 ⊆ D)
    (hPpos : ∀ x ∈ D, 0 < ⟪x.1, Q.1 - ⟪P.1, Q.1⟫_ℝ • P.1⟫_ℝ)
    (hQpos : ∀ x ∈ D, 0 < ⟪x.1, P.1 - ⟪Q.1, P.1⟫_ℝ • Q.1⟫_ℝ)
    (hne : D.Nonempty) :
    ∃ (n₂ : EuclideanSpace ℝ (Fin 3)) (O : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫_ℝ = 0 ∧ O ∈ D ∧ ⟪O.1, n₁⟫_ℝ = 0 ∧ ⟪O.1, n₂⟫_ℝ = 0 ∧
      ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          (D ∩ Metric.openHemisphere n₂)).toReal =
        ((MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere
          D).toReal / 2 := by
  set α : ℝ := Real.arccos ⟪P.1, Q.1⟫
  have hα_mem := arccos_inner_mem_Ico_of_ne_neg hPQn
  have hα_pos : 0 < α :=
    lt_of_le_of_ne hα_mem.1 (Ne.symm (mt (arccos_inner_eq_zero_iff P Q).mp hPQ))
  have hsinα_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_mem.2
  have hcosα : Real.cos α = ⟪P.1, Q.1⟫ :=
    Real.cos_arccos (inner_unitSphere_mem_Icc P Q).1 (inner_unitSphere_mem_Icc P Q).2
  let v_P : E3 := Q.1 - ⟪P.1, Q.1⟫ • P.1
  have hvP_norm : ‖v_P‖ = Real.sin α := by
    have hsq : ‖v_P‖ ^ 2 = Real.sin α ^ 2 := by
      dsimp only [v_P]
      rw [norm_sub_sq_real, norm_coe_s2, norm_smul, Real.norm_eq_abs, norm_coe_s2, mul_one,
        inner_smul_right, real_inner_comm P.1 Q.1, sq_abs, ← hcosα]
      nlinarith [Real.sin_sq_add_cos_sq α]
    nlinarith [norm_nonneg v_P]
  let e₁ : S2 := ⟨(Real.sin α)⁻¹ • v_P, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsinα_pos.le), hvP_norm,
      inv_mul_cancel₀ hsinα_pos.ne'])⟩
  have hPe₁ : ⟪P.1, e₁.1⟫ = 0 := by
    dsimp only [e₁, v_P]; rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_self_s2,
      mul_one, sub_self, mul_zero]
  have hn₁e₁ : ⟪n₁, e₁.1⟫ = 0 := by
    dsimp only [e₁, v_P]; rw [inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_comm Q.1 n₁, hQn₁, real_inner_comm P.1 n₁, hPn₁, mul_zero, sub_zero, mul_zero]
  have hQ_eq : Q = TauCeti.greatCircle P e₁ hPe₁ α := Subtype.ext (by
    rw [TauCeti.coe_greatCircle_apply, hcosα]
    simp only [e₁, v_P, smul_smul, mul_inv_cancel₀ hsinα_pos.ne', one_smul]; abel)
  let O_fun : ℝ → S2 := fun t ↦ TauCeti.greatCircle P e₁ hPe₁ (t * α)
  let n₂_fun : ℝ → E3 := fun t ↦ (-Real.sin (t * α)) • P.1 + Real.cos (t * α) • e₁.1
  have hn₂_norm : ∀ t, ‖n₂_fun t‖ = 1 := fun t ↦ by
    have hsq : ‖n₂_fun t‖ ^ 2 = 1 := by
      dsimp only [n₂_fun]
      rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, inner_smul_right, hPe₁,
        mul_zero, mul_zero, mul_zero, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, norm_coe_s2,
        norm_coe_s2, mul_one, mul_one, sq_abs, sq_abs, neg_sq, Real.sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (n₂_fun t)]
  have hn₂_ne : ∀ t, n₂_fun t ≠ 0 := fun t h0 ↦ by
    have := hn₂_norm t; rw [h0, norm_zero] at this; norm_num at this
  have hn₁n₂ : ∀ t, ⟪n₁, n₂_fun t⟫ = 0 := fun t ↦ by
    dsimp only [n₂_fun]; rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_comm P.1 n₁, hPn₁, hn₁e₁, mul_zero, mul_zero, add_zero]
  have hOn₁ : ∀ t, ⟪(O_fun t).1, n₁⟫ = 0 := fun t ↦ by
    dsimp only [O_fun]; rw [TauCeti.coe_greatCircle_apply, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, hPn₁, real_inner_comm n₁ e₁.1, hn₁e₁, mul_zero, mul_zero, add_zero]
  have hOn₂ : ∀ t, ⟪(O_fun t).1, n₂_fun t⟫ = 0 := fun t ↦ by
    dsimp only [O_fun, n₂_fun]
    simp only [TauCeti.coe_greatCircle_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, inner_smul_right, inner_self_s2, hPe₁, real_inner_comm P.1 e₁.1]
    ring
  have hO_slerp : ∀ t : ℝ, O_fun t = slerp P Q t := fun t ↦ by
    have h1 := slerp_greatCircle_eq P e₁ hPe₁ (θ₁ := 0) (θ₂ := α) (by linarith)
      (by linarith [hα_mem.2]) t
    rw [TauCeti.greatCircle_zero, ← hQ_eq] at h1; simpa [O_fun] using h1.symm
  let f : ℝ → ℝ := fun t ↦ (σ (D ∩ openHemisphere (n₂_fun t))).toReal
  have hf_cont : Continuous f := continuous_toSphere_inter_openHemisphere hopen.measurableSet
    (((Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg.smul
        continuous_const).add
      ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).smul continuous_const))
    hn₂_ne
  have hf0 : f 0 = (σ D).toReal := by
    have hsub : D ⊆ openHemisphere (n₂_fun 0) := fun x hx ↦ by
      rw [mem_openHemisphere, show n₂_fun 0 = (Real.sin α)⁻¹ • v_P by simp [n₂_fun, e₁],
        inner_smul_right]
      exact mul_pos (inv_pos.mpr hsinα_pos) (hPpos x hx)
    dsimp only [f]; rw [inter_eq_left.mpr hsub]
  have hf1 : f 1 = 0 := by
    have hemp : D ∩ openHemisphere (n₂_fun 1) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_openHemisphere, mem_empty_iff_false, iff_false, not_and,
        not_lt]; intro hx
      have hn1_eq : P.1 - ⟪Q.1, P.1⟫ • Q.1 = (-Real.sin α) • n₂_fun 1 := by
        have hQcoe : Q.1 = Real.cos α • P.1 + Real.sin α • e₁.1 := by
          rw [hQ_eq, TauCeti.coe_greatCircle_apply]
        have hcs : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by linarith [Real.sin_sq_add_cos_sq α]
        rw [real_inner_comm P.1 Q.1, ← hcosα, hQcoe]; dsimp only [n₂_fun]; rw [one_mul]
        calc P.1 - Real.cos α • (Real.cos α • P.1 + Real.sin α • e₁.1)
            = (1 - Real.cos α ^ 2) • P.1 - (Real.cos α * Real.sin α) • e₁.1 := by module
          _ = Real.sin α ^ 2 • P.1 - (Real.cos α * Real.sin α) • e₁.1 := by rw [hcs]
          _ = (-Real.sin α) • ((-Real.sin α) • P.1 + Real.cos α • e₁.1) := by module
      have hposQ := hQpos x hx; rw [hn1_eq, inner_smul_right] at hposQ; nlinarith
    dsimp only [f]; rw [hemp, measure_empty, ENNReal.toReal_zero]
  have hA_pos : 0 < (σ D).toReal :=
    ENNReal.toReal_pos (σ_pos_of_isOpen_nonempty hopen hne).ne' (σ_ne_top D)
  obtain ⟨t, ht_Icc, ht_eq⟩ := intermediate_value_Icc' (f := f) zero_le_one hf_cont.continuousOn
    (show (σ D).toReal / 2 ∈ Icc (f 1) (f 0) by rw [hf0, hf1]; exact ⟨by linarith, by linarith⟩)
  have ht_Ioo : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by rw [← h0, hf0] at ht_eq; linarith,
      lt_of_le_of_ne ht_Icc.2 fun h1 ↦ by rw [h1, hf1] at ht_eq; linarith⟩
  exact ⟨n₂_fun t, O_fun t, hn₂_norm t, hn₁n₂ t, hO_slerp t ▸ hchord ⟨t, ht_Ioo, rfl⟩,
    hOn₁ t, hOn₂ t, ht_eq⟩

end PaperLib.InnerProductGeometry
