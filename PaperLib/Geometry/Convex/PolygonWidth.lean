module

public import PaperLib.Geometry.Convex.AffineDiameter
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Minimum Width of Convex Polytopes and Diameter Extreme-Point Attainment

This module develops under standard Lean axioms the minimum-width theory
(`PaperLib.ConvexBody.minimumWidth`) of convex bodies and planar convex polytopes, together with
extreme-point attainment and acute-support structure of Euclidean polytope diameters:

1. **Minimum width of convex bodies (`PaperLib.ConvexBody.minimumWidth`)**:
   - Metric-diameter upper bound (`PaperLib.ConvexBody.minimumWidth_le_diam`) in arbitrary real
     normed spaces.
   - Attainment on the unit dual sphere in nontrivial finite-dimensional real inner product spaces
     (`PaperLib.ConvexBody.exists_unit_width_eq_minimumWidth`), strict positivity when `interior K`
     is nonempty (`PaperLib.ConvexBody.minimumWidth_pos_of_interior_nonempty`), and upper bounds by
     affine diameters (`PaperLib.ConvexBody.minimumWidth_le_dist_of_isAffineDiameter`).
2. **Polytope extreme-point support and diameter attainment**:
   - Every continuous linear functional on a nonempty polytope `Convex.IsPolytope (K : Set E)` in a
     real inner product space attains its maximum at an extreme point `(K : Set E).extremePoints ℝ`
     (`PaperLib.ConvexBody.exists_extremePoint_mem_supportFace`).
   - On any nontrivial polytope `K`, `Metric.diam (K : Set E)` is attained between two distinct
     extreme points forming an `IsAffineDiameter` with strictly positive inner products against all
     other points (`PaperLib.ConvexBody.exists_extremePoints_dist_eq_diam_and_acute`).
3. **Houle--Toussaint planar polytope minimum-width theorem**:
   - `PaperLib.ConvexBody.exists_flush_edge_and_projecting_vertex_minimumWidth`: on any planar
     convex polytope `K : ConvexBody (EuclideanSpace ℝ (Fin 2))` with nonempty interior,
     `PaperLib.ConvexBody.minimumWidth K` is realized by parallel supporting lines flush with a
     nondegenerate edge `segment ℝ a b` on one side and an extreme point `c` on the opposite side
     whose orthogonal projection onto `affineSpan ℝ {a, b}` lies in `segment ℝ a b` (and strictly
     inside `openSegment ℝ a b` whenever the opposite supporting face is a singleton `{c}`, while
     parallel opposite supporting edges overlap along a positive-length open interval).

## Main definitions

- `PaperLib.ConvexBody.minimumWidth`: infimum of directional widths over the dual unit sphere.

## Main results

- `PaperLib.ConvexBody.minimumWidth_nonneg`,
  `PaperLib.ConvexBody.minimumWidth_le_width_of_mem_sphere`,
  `PaperLib.ConvexBody.minimumWidth_le_width_of_norm_eq_one`,
  `PaperLib.ConvexBody.minimumWidth_le_diam`,
  `PaperLib.ConvexBody.exists_unit_width_eq_minimumWidth`,
  `PaperLib.ConvexBody.minimumWidth_pos_of_interior_nonempty`,
  `PaperLib.ConvexBody.minimumWidth_le_dist_of_isAffineDiameter`
- `PaperLib.ConvexBody.exists_extremePoint_mem_supportFace`,
  `PaperLib.ConvexBody.exists_extremePoints_dist_eq_diam_and_acute`
- `PaperLib.ConvexBody.exists_flush_edge_and_projecting_vertex_minimumWidth`

## References

- H. G. Eggleston, *Convexity*, Cambridge University Press, 1958,
  DOI `10.1017/cbo9780511566172`.
- M. E. Houle and G. T. Toussaint, *Computing the width of a set*, IEEE Trans. Pattern Anal. Mach.
  Intell. **10** (1988), no. 5, 761–765, DOI `10.1109/34.6790`.
- H. Martini, L. Montejano, and D. Oliveros, *Bodies of Constant Width*, Springer, 2019,
  DOI `10.1007/978-3-030-03868-7`.
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry*, 3rd ed.,
  Springer, 2008, DOI `10.1007/978-3-540-77974-2`.
-/

public section

open Set Metric Topology BigOperators
open scoped RealInnerProductSpace

namespace PaperLib.ConvexBody

/-! ### 1. Minimum Width, Attainment, Positivity, and Diameter Bounds -/

section MinimumWidthGeneral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Minimum width** (thickness) of a convex body `K : _root_.ConvexBody V`: infimum of
directional widths `K.width f` over unit-norm continuous linear functionals
`f ∈ Metric.sphere 0 1`. -/
noncomputable def minimumWidth (K : _root_.ConvexBody V) : ℝ :=
  sInf (K.width '' Metric.sphere (0 : StrongDual ℝ V) 1)

/-- Definitional unfolding of `PaperLib.ConvexBody.minimumWidth`. -/
theorem minimumWidth_def (K : _root_.ConvexBody V) :
    minimumWidth K = sInf (K.width '' Metric.sphere (0 : StrongDual ℝ V) 1) := by
  rfl

/-- `PaperLib.ConvexBody.minimumWidth` is nonnegative for every convex body `K`. -/
theorem minimumWidth_nonneg (K : _root_.ConvexBody V) : 0 ≤ minimumWidth K :=
  Real.sInf_nonneg <| by rintro _ ⟨f, _, rfl⟩; exact K.width_nonneg f

/-- `PaperLib.ConvexBody.minimumWidth K` is at most the directional width `K.width f` for any
functional `f` on the dual unit sphere. -/
theorem minimumWidth_le_width_of_mem_sphere (K : _root_.ConvexBody V)
    {f : StrongDual ℝ V} (hf : f ∈ Metric.sphere (0 : StrongDual ℝ V) 1) :
    minimumWidth K ≤ K.width f :=
  csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact K.width_nonneg g⟩ ⟨f, hf, rfl⟩

/-- `PaperLib.ConvexBody.minimumWidth K` is at most the directional width `K.width f` for any
unit-norm continuous linear functional `f` (`‖f‖ = 1`). -/
theorem minimumWidth_le_width_of_norm_eq_one (K : _root_.ConvexBody V)
    {f : StrongDual ℝ V} (hf : ‖f‖ = 1) :
    minimumWidth K ≤ K.width f :=
  minimumWidth_le_width_of_mem_sphere K (by simpa [mem_sphere_zero_iff_norm] using hf)

/-- **Metric-diameter upper bound on `minimumWidth`**: for every convex body
`K : _root_.ConvexBody V` in a real normed space, `minimumWidth K ≤ Metric.diam (K : Set V)`. -/
theorem minimumWidth_le_diam (K : _root_.ConvexBody V) :
    minimumWidth K ≤ Metric.diam (K : Set V) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hs : Metric.sphere (0 : StrongDual ℝ V) 1 = ∅ :=
      Metric.sphere_eq_empty_of_subsingleton one_ne_zero
    rw [minimumWidth_def, hs, Set.image_empty, Real.sInf_empty]
    exact Metric.diam_nonneg
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨f, hf_norm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
    obtain ⟨x, hxF⟩ := K.exists_mem_supportFace f
    obtain ⟨y, hyF⟩ := K.exists_mem_supportFace (-f)
    obtain ⟨hxK, hfx⟩ := K.mem_supportFace.mp hxF
    obtain ⟨hyK, hfy⟩ := K.mem_supportFace.mp hyF
    have hxy : ‖x - y‖ ≤ Metric.diam (K : Set V) := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem K.isBounded hxK hyK
    calc minimumWidth K ≤ K.width f := minimumWidth_le_width_of_norm_eq_one K hf_norm
      _ = K.supportFun f + K.supportFun (-f) := K.width_def f
      _ = f (x - y) := by rw [← hfx, ← hfy, neg_apply, ← sub_eq_add_neg, ← map_sub]
      _ ≤ ‖f (x - y)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖x - y‖ := f.le_opNorm (x - y)
      _ ≤ 1 * Metric.diam (K : Set V) := by rw [hf_norm]; gcongr
      _ = Metric.diam (K : Set V) := one_mul _

end MinimumWidthGeneral

section InnerProductMinimumWidth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma continuous_width_toDual [CompleteSpace E] (K : _root_.ConvexBody E) :
    Continuous (fun u : E ↦ K.width (InnerProductSpace.toDual ℝ E u)) := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      K.supportFun :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_supportFun_sub_le f g
  have h1 : Continuous (fun u : E ↦ K.supportFun (InnerProductSpace.toDual ℝ E u)) :=
    hlip.continuous.comp (InnerProductSpace.toDual ℝ E).continuous
  have h2 : Continuous (fun u : E ↦ K.supportFun (-InnerProductSpace.toDual ℝ E u)) :=
    hlip.continuous.comp (InnerProductSpace.toDual ℝ E).continuous.neg
  simp_rw [K.width_def]
  exact h1.add h2

/-- In any nontrivial finite-dimensional real inner product space, `minimumWidth K` is attained at a
unit vector `u` (`‖u‖ = 1`). -/
theorem exists_unit_width_eq_minimumWidth [FiniteDimensional ℝ E] [Nontrivial E]
    (K : _root_.ConvexBody E) :
    ∃ u : E, ‖u‖ = 1 ∧ K.width (InnerProductSpace.toDual ℝ E u) = minimumWidth K := by
  have hs_ne : (Metric.sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hs_cpt : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere 0 1
  obtain ⟨u, hu_mem, hu_min⟩ :=
    hs_cpt.exists_isMinOn hs_ne (continuous_width_toDual K).continuousOn
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_mem
  refine ⟨u, hu_norm, le_antisymm ?_ ?_⟩
  · rw [minimumWidth_def]
    have hf_ne : (K.width '' Metric.sphere (0 : StrongDual ℝ E) 1).Nonempty :=
      ⟨K.width (InnerProductSpace.toDual ℝ E u), InnerProductSpace.toDual ℝ E u,
        mem_sphere_zero_iff_norm.mpr (by rw [LinearIsometryEquiv.norm_map, hu_norm]), rfl⟩
    refine le_csInf hf_ne ?_
    rintro _ ⟨f, hf_sph, rfl⟩
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hv_sph : v ∈ Metric.sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm]
      simpa [v] using mem_sphere_zero_iff_norm.mp hf_sph
    have hfv : InnerProductSpace.toDual ℝ E v = f :=
      (InnerProductSpace.toDual ℝ E).apply_symm_apply f
    rw [← hfv]
    exact hu_min hv_sph
  · have hdu_norm : ‖InnerProductSpace.toDual ℝ E u‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hu_norm]
    exact minimumWidth_le_width_of_norm_eq_one K hdu_norm

/-- If `K` has nonempty topological interior in a nontrivial finite-dimensional real inner product
space, then `0 < minimumWidth K`. -/
theorem minimumWidth_pos_of_interior_nonempty [FiniteDimensional ℝ E] [Nontrivial E]
    {K : _root_.ConvexBody E} (hint : (interior (K : Set E)).Nonempty) :
    0 < minimumWidth K := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_width_eq_minimumWidth K
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hx₀)
  have hp : x₀ + (r / 2) • u ∈ (K : Set E) := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (half_pos hr_pos).le]
    exact half_lt_self hr_pos
  have hm : x₀ - (r / 2) • u ∈ (K : Set E) := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hu_norm, mul_one,
      Real.norm_of_nonneg (half_pos hr_pos).le]
    exact half_lt_self hr_pos
  let f := InnerProductSpace.toDual ℝ E u
  have h1 := K.apply_le_supportFun f hp
  have h2 := K.apply_le_supportFun (-f) hm
  have hdiff : f (x₀ + (r / 2) • u) + (-f) (x₀ - (r / 2) • u) = r := by
    simp only [f, neg_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
    ring
  rw [← hu_eq, K.width_def]
  linarith

/-- **Affine-diameter upper bound on `minimumWidth`**: if `(p, q)` is an affine diameter of `K`,
then `minimumWidth K ≤ dist p q`. -/
theorem minimumWidth_le_dist_of_isAffineDiameter {K : _root_.ConvexBody E} {p q : E}
    (hd : Convex.IsAffineDiameter (K : Set E) p q) :
    minimumWidth K ≤ dist p q := by
  rcases hd with ⟨_, _, u, hu_ne, hmax, hmin, _⟩
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let v : E := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_pos.ne']
  let f : StrongDual ℝ E := innerSL ℝ v
  have hf_norm : ‖f‖ = 1 := by rw [innerSL_apply_norm, hv_norm]
  have hsup1 : K.supportFun f ≤ ⟪v, q⟫ := by
    refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
    simp only [f, v, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm x u, real_inner_comm q u]
    exact mul_le_mul_of_nonneg_left (hmax x hx) (inv_nonneg.mpr hu_pos.le)
  have hsup2 : K.supportFun (-f) ≤ -⟪v, p⟫ := by
    refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
    simp only [f, v, neg_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real]
    rw [real_inner_comm x u, real_inner_comm p u, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hmin x hx) (inv_nonneg.mpr hu_pos.le)
  calc minimumWidth K ≤ K.width f := minimumWidth_le_width_of_norm_eq_one K hf_norm
    _ = K.supportFun f + K.supportFun (-f) := K.width_def f
    _ ≤ ⟪v, q⟫ + -⟪v, p⟫ := add_le_add hsup1 hsup2
    _ = ⟪v, q - p⟫ := by rw [inner_sub_right]; ring
    _ ≤ ‖v‖ * ‖q - p‖ := real_inner_le_norm v (q - p)
    _ = dist p q := by rw [hv_norm, one_mul, dist_comm, dist_eq_norm]

end InnerProductMinimumWidth

/-! ### 2. Polytope Extreme-Point Support and Diameter Attainment -/

section PolytopeDiameterAndSupport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every continuous linear functional on a polytope `K : _root_.ConvexBody E` in a real inner
product space attains its maximum at an extreme point of `(K : Set E)`. -/
theorem exists_extremePoint_mem_supportFace (K : _root_.ConvexBody E)
    (hpoly : Convex.IsPolytope (K : Set E)) (f : StrongDual ℝ E) :
    ∃ v ∈ (K : Set E).extremePoints ℝ, v ∈ K.supportFace f := by
  classical
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hS
    exact Set.not_nonempty_empty (hS ▸ K.nonempty)
  obtain ⟨s₀, hs₀S, hs₀_max⟩ := S.exists_max_image (fun x ↦ f x) hS_ne
  have hs₀K : s₀ ∈ (K : Set E) := hS ▸ subset_convexHull ℝ (S : Set E) hs₀S
  have hsup_eq : K.supportFun f = f s₀ := by
    refine le_antisymm (K.supportFun_le_iff.mpr ?_) (K.apply_le_supportFun f hs₀K)
    have hsub : (K : Set E) ⊆ {x : E | f x ≤ f s₀} := by
      rw [← hS]
      exact convexHull_min (fun x hx ↦ hs₀_max x hx)
        ((convex_Iic (f s₀)).linear_preimage f.toLinearMap)
    exact fun x hx ↦ hsub hx
  let SF := S.filter (fun x ↦ x ∈ K.supportFace f)
  have hSF_ne : SF.Nonempty :=
    ⟨s₀, Finset.mem_filter.mpr ⟨hs₀S, K.mem_supportFace.mpr ⟨hs₀K, hsup_eq.symm⟩⟩⟩
  obtain ⟨v, hv_SF, hv_norm⟩ := SF.exists_max_image (fun x ↦ ‖x‖) hSF_ne
  have hv_face : v ∈ K.supportFace f := (Finset.mem_filter.mp hv_SF).2
  refine ⟨v, ?_, hv_face⟩
  rw [mem_extremePoints_iff_left]
  refine ⟨(K.mem_supportFace.mp hv_face).1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
  have hextr : IsExtreme ℝ (K : Set E) (K.supportFace f) := (K.isExposed_supportFace f).isExtreme
  have hx₁F : x₁ ∈ K.supportFace f := hextr.2 hx₁ hx₂ hv_face hseg
  have hx₂F : x₂ ∈ K.supportFace f := by
    rw [openSegment_symm] at hseg
    exact hextr.2 hx₂ hx₁ hv_face hseg
  have face_norm_le : ∀ z ∈ K.supportFace f, ‖z‖ ≤ ‖v‖ := by
    intro z hz
    have hz_hull : z ∈ convexHull ℝ (S : Set E) := hS.symm ▸ (K.mem_supportFace.mp hz).1
    rw [Finset.convexHull_eq] at hz_hull
    obtain ⟨w, hw0, hw1, hcomb⟩ := hz_hull
    have hzf : f z = K.supportFun f := (K.mem_supportFace.mp hz).2
    rw [← hcomb, S.centerMass_eq_of_sum_1 id hw1] at hzf ⊢
    simp only [id_eq, map_sum, map_smul, smul_eq_mul] at hzf
    have hdiff_zero : ∑ s ∈ S, w s * (K.supportFun f - f s) = 0 := by
      calc ∑ s ∈ S, w s * (K.supportFun f - f s)
        _ = (∑ s ∈ S, w s) * K.supportFun f - ∑ s ∈ S, w s * f s := by
            rw [Finset.sum_mul]; simp [mul_sub, Finset.sum_sub_distrib]
        _ = 1 * K.supportFun f - K.supportFun f := by rw [hw1, hzf]
        _ = 0 := by ring
    have s_mem_K : ∀ s ∈ S, s ∈ K := fun s hs ↦ by
      have hm : s ∈ (K : Set E) := hS ▸ subset_convexHull ℝ (S : Set E) (Finset.mem_coe.mpr hs)
      exact hm
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
      mul_nonneg (hw0 s hs) (sub_nonneg.mpr
        (K.apply_le_supportFun f (s_mem_K s hs)))).mp hdiff_zero
    calc ‖∑ s ∈ S, w s • s‖ ≤ ∑ s ∈ S, ‖w s • s‖ := norm_sum_le S _
      _ = ∑ s ∈ S, w s * ‖s‖ :=
          Finset.sum_congr rfl fun s hs ↦ by rw [norm_smul, Real.norm_of_nonneg (hw0 s hs)]
      _ ≤ ∑ s ∈ S, w s * ‖v‖ := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          by_cases hws : w s = 0
          · simp [hws]
          · have hfs : f s = K.supportFun f := by
              have h0 := (mul_eq_zero.mp (hall_zero s hs)).resolve_left hws
              linarith
            have hs_SF : s ∈ SF := Finset.mem_filter.mpr
              ⟨hs, K.mem_supportFace.mpr ⟨s_mem_K s hs, hfs⟩⟩
            exact mul_le_mul_of_nonneg_left (hv_norm s hs_SF) (hw0 s hs)
      _ = (∑ s ∈ S, w s) * ‖v‖ := (Finset.sum_mul S w ‖v‖).symm
      _ = ‖v‖ := by rw [hw1, one_mul]
  rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
  have hn1 := face_norm_le x₁ hx₁F
  have hn2 := face_norm_le x₂ hx₂F
  have hid : ‖a • x₁ + b • x₂‖ ^ 2 =
      a * ‖x₁‖ ^ 2 + b * ‖x₂‖ ^ 2 - a * b * ‖x₁ - x₂‖ ^ 2 := by
    have h1 : ‖a • x₁ + b • x₂‖ ^ 2 =
        a ^ 2 * ‖x₁‖ ^ 2 + 2 * a * b * ⟪x₁, x₂⟫ + b ^ 2 * ‖x₂‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, real_inner_comm x₂ x₁]
      ring
    rw [h1, norm_sub_sq_real]
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    ring
  have h1_sq : ‖x₁‖ ^ 2 ≤ ‖a • x₁ + b • x₂‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x₁]) hn1
  have h2_sq : ‖x₂‖ ^ 2 ≤ ‖a • x₁ + b • x₂‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x₂]) hn2
  have hdiff_le : a * b * ‖x₁ - x₂‖ ^ 2 ≤ 0 := by nlinarith
  have hab_pos : 0 < a * b := mul_pos ha hb
  have hsq_zero : ‖x₁ - x₂‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hdiff_le hab_pos
  have hnorm_zero : ‖x₁ - x₂‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq_zero (sq_nonneg _))
  have hx12 : x₁ = x₂ := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  subst hx12
  rw [← add_smul, hab, one_smul]

/-- **Polytope diameter attainment at extreme points with strict acute support**: on any nontrivial
polytope `K : _root_.ConvexBody E` in a real inner product space, `Metric.diam (K : Set E)` is
attained at two distinct extreme points `p, q ∈ (K : Set E).extremePoints ℝ` that form an affine
diameter `Convex.IsAffineDiameter (K : Set E) q p` and satisfy strict acute inner-product bounds
`0 < ⟪x - p, q - p⟫` for all `x ∈ K \ {p}` and `0 < ⟪x - q, p - q⟫` for all `x ∈ K \ {q}`. -/
theorem exists_extremePoints_dist_eq_diam_and_acute (K : _root_.ConvexBody E)
    (hpoly : Convex.IsPolytope (K : Set E)) (hnt : (K : Set E).Nontrivial) :
    ∃ p ∈ (K : Set E).extremePoints ℝ, ∃ q ∈ (K : Set E).extremePoints ℝ,
      p ≠ q ∧ dist p q = Metric.diam (K : Set E) ∧
      Convex.IsAffineDiameter (K : Set E) q p ∧
      (∀ x ∈ (K : Set E), x ≠ p → 0 < ⟪x - p, q - p⟫) ∧
      (∀ x ∈ (K : Set E), x ≠ q → 0 < ⟪x - q, p - q⟫) := by
  classical
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at hS
    exact Set.not_nonempty_empty (hS ▸ hnt.nonempty)
  obtain ⟨⟨p, q⟩, hpq_mem, hpq_max⟩ :=
    (S ×ˢ S).exists_max_image (fun z : E × E ↦ dist z.1 z.2) (hS_ne.product hS_ne)
  rcases Finset.mem_product.mp hpq_mem with ⟨hpS, hqS⟩
  have hpK : p ∈ (K : Set E) := hS ▸ subset_convexHull ℝ (S : Set E) hpS
  have hqK : q ∈ (K : Set E) := hS ▸ subset_convexHull ℝ (S : Set E) hqS
  have hball_S : ∀ z ∈ (K : Set E), ∀ s ∈ S, dist z s ≤ dist p q := by
    intro z hz s hs
    have hsub : (K : Set E) ⊆ Metric.closedBall s (dist p q) := by
      rw [← hS]
      exact convexHull_min
        (fun t ht ↦ Metric.mem_closedBall.mpr
          (hpq_max (t, s) (Finset.mem_product.mpr ⟨ht, hs⟩)))
        (convex_closedBall s (dist p q))
    exact Metric.mem_closedBall.mp (hsub hz)
  have hall_le : ∀ x ∈ (K : Set E), ∀ y ∈ (K : Set E), dist x y ≤ dist p q := by
    intro x hx y hy
    have hsub : (K : Set E) ⊆ Metric.closedBall x (dist p q) := by
      rw [← hS]
      exact convexHull_min
        (fun s hs ↦ Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hball_S x hx s hs))
        (convex_closedBall x (dist p q))
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hsub hy)
  have hdiam_eq : dist p q = Metric.diam (K : Set E) :=
    le_antisymm (Metric.dist_le_diam_of_mem K.isBounded hpK hqK)
      (Metric.diam_le_of_forall_dist_le dist_nonneg hall_le)
  obtain ⟨z₁, hz₁, z₂, hz₂, hz₁₂⟩ := hnt
  have hpos_diam : 0 < dist p q := lt_of_lt_of_le (dist_pos.mpr hz₁₂) (hall_le z₁ hz₁ z₂ hz₂)
  have hpq_ne : p ≠ q := dist_pos.mp hpos_diam
  have acute_of_max : ∀ u v : E, u ∈ (K : Set E) → v ∈ (K : Set E) →
      (∀ x ∈ (K : Set E), dist x v ≤ dist u v) →
      u ∈ (K : Set E).extremePoints ℝ ∧ ∀ x ∈ (K : Set E), x ≠ u → 0 < ⟪x - u, v - u⟫ := by
    intro u v hu hv hmax_uv
    have hacute : ∀ x ∈ (K : Set E), x ≠ u → 0 < ⟪x - u, v - u⟫ := by
      intro x hx hxu
      have h1 : ‖x - v‖ ≤ ‖u - v‖ := by simpa [dist_eq_norm] using hmax_uv x hx
      have hsq : ‖x - v‖ ^ 2 ≤ ‖u - v‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (x - v)]) h1
      have hid : ‖x - v‖ ^ 2 = ‖x - u‖ ^ 2 - 2 * ⟪x - u, v - u⟫ + ‖v - u‖ ^ 2 := by
        rw [show x - v = (x - u) - (v - u) by abel, norm_sub_sq_real]
      rw [norm_sub_rev u v] at hsq
      have hpos_xu : 0 < ‖x - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxu))
      linarith
    refine ⟨?_, hacute⟩
    rw [mem_extremePoints_iff_left]
    refine ⟨hu, fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    by_contra hx₁u
    have hlin : a • (x₁ - u) + b • (x₂ - u) = 0 := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, hcomb, ← add_smul, hab, one_smul, sub_self]
    have hx₂u : x₂ ≠ u := by
      intro heq
      rw [heq, sub_self, smul_zero, add_zero] at hlin
      exact hx₁u (sub_eq_zero.mp ((smul_eq_zero.mp hlin).resolve_left ha.ne'))
    have hi1 := hacute x₁ hx₁ hx₁u
    have hi2 := hacute x₂ hx₂ hx₂u
    have hzero : a * ⟪x₁ - u, v - u⟫ + b * ⟪x₂ - u, v - u⟫ = 0 := by
      calc a * ⟪x₁ - u, v - u⟫ + b * ⟪x₂ - u, v - u⟫
        _ = ⟪a • (x₁ - u) + b • (x₂ - u), v - u⟫ := by
            rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
              RCLike.conj_to_real]
        _ = 0 := by rw [hlin, inner_zero_left]
    nlinarith
  obtain ⟨hp_ext, hp_acute⟩ := acute_of_max p q hpK hqK (fun x hx ↦ hall_le x hx q hqK)
  obtain ⟨hq_ext, hq_acute⟩ := acute_of_max q p hqK hpK
    (fun x hx ↦ (hall_le x hx p hpK).trans_eq (dist_comm p q))
  refine ⟨p, hp_ext, q, hq_ext, hpq_ne, hdiam_eq, ?_, hp_acute, hq_acute⟩
  refine ⟨hqK, hpK, p - q, sub_ne_zero.mpr hpq_ne, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxp : x = p
    · subst hxp; exact le_rfl
    · have h := hp_acute x hx hxp
      have hid : ⟪p, p - q⟫ - ⟪x, p - q⟫ = ⟪x - p, q - p⟫ := by
        rw [← inner_sub_left, ← neg_sub x p, inner_neg_left, ← inner_neg_right, neg_sub]
      linarith
  · intro x hx
    by_cases hxq : x = q
    · subst hxq; exact le_rfl
    · have h := hq_acute x hx hxq
      have hid : ⟪x, p - q⟫ - ⟪q, p - q⟫ = ⟪x - q, p - q⟫ := (inner_sub_left x q (p - q)).symm
      linarith
  · have hpos : 0 < ⟪p - q, p - q⟫ :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr hpq_ne)
    rw [inner_sub_left] at hpos
    linarith

end PolytopeDiameterAndSupport

/-! ### 3. Houle--Toussaint Planar Polytope Minimum-Width Theorem -/

section PlanarPolytopeWidth

private def perpVec2 (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-u 1, u 0]

@[local simp]
private theorem perpVec2_apply_zero (u : EuclideanSpace ℝ (Fin 2)) : perpVec2 u 0 = -u 1 := by
  rfl

@[local simp]
private theorem perpVec2_apply_one (u : EuclideanSpace ℝ (Fin 2)) : perpVec2 u 1 = u 0 := by
  rfl

@[local simp]
private theorem inner_self_perpVec2 (u : EuclideanSpace ℝ (Fin 2)) : ⟪u, perpVec2 u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [perpVec2]
  ring

@[local simp]
private theorem norm_perpVec2 (u : EuclideanSpace ℝ (Fin 2)) : ‖perpVec2 u‖ = ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [perpVec2, add_comm]

private lemma eq_of_inner_unit_and_perpVec2 {u x y : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (h1 : ⟪x, u⟫ = ⟪y, u⟫) (h2 : ⟪x, perpVec2 u⟫ = ⟪y, perpVec2 u⟫) : x = y := by
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rwa [Real.sq_sqrt (by positivity), one_pow] at h
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h1 h2
  simp only [RCLike.inner_apply, RCLike.conj_to_real, perpVec2_apply_zero,
    perpVec2_apply_one] at h1 h2
  ext i
  fin_cases i
  · change x 0 = y 0
    linear_combination (y 0 - x 0) * hu_sq + u 0 * h1 - u 1 * h2
  · change x 1 = y 1
    linear_combination (y 1 - x 1) * hu_sq + u 1 * h1 + u 0 * h2

private lemma exists_supportFace_segment_endpoints
    (K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ∈ (K : Set _).extremePoints ℝ ∧ q ∈ (K : Set _).extremePoints ℝ ∧
      K.supportFace (InnerProductSpace.toDual ℝ _ w) = segment ℝ p q ∧
      ⟪p, perpVec2 w⟫ ≤ ⟪q, perpVec2 w⟫ ∧
      ∀ x ∈ K.supportFace (InnerProductSpace.toDual ℝ _ w),
        ⟪p, perpVec2 w⟫ ≤ ⟪x, perpVec2 w⟫ ∧ ⟪x, perpVec2 w⟫ ≤ ⟪q, perpVec2 w⟫ := by
  let fw := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) w
  have hF_cpt := K.isCompact_supportFace fw
  have hF_ne := K.nonempty_supportFace fw
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x, perpVec2 w⟫) :=
    continuous_id.inner continuous_const
  obtain ⟨p, hpF, hp_min⟩ := hF_cpt.exists_isMinOn hF_ne hcont.continuousOn
  obtain ⟨q, hqF, hq_max⟩ := hF_cpt.exists_isMaxOn hF_ne hcont.continuousOn
  have hextrF : IsExtreme ℝ (K : Set _) (K.supportFace fw) :=
    (K.isExposed_supportFace fw).isExtreme
  have hp_ext : p ∈ (K : Set _).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨(K.mem_supportFace.mp hpF).1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    have hx₁F : x₁ ∈ K.supportFace fw := hextrF.2 hx₁ hx₂ hpF hseg
    have hx₂F : x₂ ∈ K.supportFace fw := by
      rw [openSegment_symm] at hseg
      exact hextrF.2 hx₂ hx₁ hpF hseg
    rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    have hmin1 : ⟪p, perpVec2 w⟫ ≤ ⟪x₁, perpVec2 w⟫ := hp_min hx₁F
    have hmin2 : ⟪p, perpVec2 w⟫ ≤ ⟪x₂, perpVec2 w⟫ := hp_min hx₂F
    have hcomb_in : α * ⟪x₁, perpVec2 w⟫ + β * ⟪x₂, perpVec2 w⟫ = ⟪p, perpVec2 w⟫ := by
      rw [← hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
    have hx₁_perp : ⟪x₁, perpVec2 w⟫ = ⟪p, perpVec2 w⟫ := by
      have hdiff0 :
          α * (⟪x₁, perpVec2 w⟫ - ⟪p, perpVec2 w⟫) +
            β * (⟪x₂, perpVec2 w⟫ - ⟪p, perpVec2 w⟫) = 0 := by
        linear_combination hcomb_in - ⟪p, perpVec2 w⟫ * hαβ
      have h20 : 0 ≤ β * (⟪x₂, perpVec2 w⟫ - ⟪p, perpVec2 w⟫) :=
        mul_nonneg hβ.le (sub_nonneg.mpr hmin2)
      have h10 : α * (⟪x₁, perpVec2 w⟫ - ⟪p, perpVec2 w⟫) ≤ 0 := by linarith
      have hle := nonpos_of_mul_nonpos_right h10 hα
      linarith
    have hx₁_u : ⟪x₁, w⟫ = ⟪p, w⟫ := by
      have h1 : fw x₁ = fw p :=
        (K.mem_supportFace.mp hx₁F).2.trans (K.mem_supportFace.mp hpF).2.symm
      simpa only [fw, InnerProductSpace.toDual_apply_apply, real_inner_comm _ w] using h1
    exact eq_of_inner_unit_and_perpVec2 hw hx₁_u hx₁_perp
  have hq_ext : q ∈ (K : Set _).extremePoints ℝ := by
    rw [mem_extremePoints_iff_left]
    refine ⟨(K.mem_supportFace.mp hqF).1, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    have hx₁F : x₁ ∈ K.supportFace fw := hextrF.2 hx₁ hx₂ hqF hseg
    have hx₂F : x₂ ∈ K.supportFace fw := by
      rw [openSegment_symm] at hseg
      exact hextrF.2 hx₂ hx₁ hqF hseg
    rcases hseg with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    have hmax1 : ⟪x₁, perpVec2 w⟫ ≤ ⟪q, perpVec2 w⟫ := hq_max hx₁F
    have hmax2 : ⟪x₂, perpVec2 w⟫ ≤ ⟪q, perpVec2 w⟫ := hq_max hx₂F
    have hcomb_in : α * ⟪x₁, perpVec2 w⟫ + β * ⟪x₂, perpVec2 w⟫ = ⟪q, perpVec2 w⟫ := by
      rw [← hcomb, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
    have hx₁_perp : ⟪x₁, perpVec2 w⟫ = ⟪q, perpVec2 w⟫ := by
      have hdiff0 :
          α * (⟪q, perpVec2 w⟫ - ⟪x₁, perpVec2 w⟫) +
            β * (⟪q, perpVec2 w⟫ - ⟪x₂, perpVec2 w⟫) = 0 := by
        linear_combination ⟪q, perpVec2 w⟫ * hαβ - hcomb_in
      have h20 : 0 ≤ β * (⟪q, perpVec2 w⟫ - ⟪x₂, perpVec2 w⟫) :=
        mul_nonneg hβ.le (sub_nonneg.mpr hmax2)
      have h10 : α * (⟪q, perpVec2 w⟫ - ⟪x₁, perpVec2 w⟫) ≤ 0 := by linarith
      have hle := nonpos_of_mul_nonpos_right h10 hα
      linarith
    have hx₁_u : ⟪x₁, w⟫ = ⟪q, w⟫ := by
      have h1 : fw x₁ = fw q :=
        (K.mem_supportFace.mp hx₁F).2.trans (K.mem_supportFace.mp hqF).2.symm
      simpa only [fw, InnerProductSpace.toDual_apply_apply, real_inner_comm _ w] using h1
    exact eq_of_inner_unit_and_perpVec2 hw hx₁_u hx₁_perp
  have hseg_eq : K.supportFace fw = segment ℝ p q := by
    refine Subset.antisymm (fun x hx ↦ ?_) ((K.convex_supportFace fw).segment_subset hpF hqF)
    have hmin_x : ⟪p, perpVec2 w⟫ ≤ ⟪x, perpVec2 w⟫ := hp_min hx
    have hmax_x : ⟪x, perpVec2 w⟫ ≤ ⟪q, perpVec2 w⟫ := hq_max hx
    by_cases hpq_perp : ⟪p, perpVec2 w⟫ = ⟪q, perpVec2 w⟫
    · have hxp : x = p := eq_of_inner_unit_and_perpVec2 hw
        (by simpa [fw, InnerProductSpace.toDual_apply_apply, real_inner_comm _ w] using
          (K.mem_supportFace.mp hx).2.trans (K.mem_supportFace.mp hpF).2.symm)
        (le_antisymm (hmax_x.trans_eq hpq_perp.symm) hmin_x)
      exact hxp ▸ left_mem_segment ℝ p q
    · have hlt : ⟪p, perpVec2 w⟫ < ⟪q, perpVec2 w⟫ := lt_of_le_of_ne (hp_min hqF) hpq_perp
      let t := (⟪x, perpVec2 w⟫ - ⟪p, perpVec2 w⟫) / (⟪q, perpVec2 w⟫ - ⟪p, perpVec2 w⟫)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hmin_x) (sub_pos.mpr hlt).le
      have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hmax_x _)
      let y := (1 - t) • p + t • q
      have hy_seg : y ∈ segment ℝ p q := ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩
      have hyF : y ∈ K.supportFace fw := (K.convex_supportFace fw).segment_subset hpF hqF hy_seg
      have hxy : x = y := eq_of_inner_unit_and_perpVec2 hw
        (by simpa [fw, InnerProductSpace.toDual_apply_apply, real_inner_comm _ w] using
          (K.mem_supportFace.mp hx).2.trans (K.mem_supportFace.mp hyF).2.symm)
        (by
          simp only [y, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          have hne_sub : ⟪q, perpVec2 w⟫ - ⟪p, perpVec2 w⟫ ≠ 0 := (sub_pos.mpr hlt).ne'
          dsimp [t]
          field_simp [hne_sub]
          ring)
      exact hxy ▸ hy_seg
  exact ⟨p, q, hp_ext, hq_ext, hseg_eq, hp_min hqF, fun x hx ↦ ⟨hp_min hx, hq_max hx⟩⟩

private lemma strict_overlap_of_width_eq_minimumWidth
    (K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hw_pos : 0 < minimumWidth K)
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) = (K : Set _))
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1)
    (hmin : K.width (InnerProductSpace.toDual ℝ _ w) = minimumWidth K)
    {pPos qPos pNeg qNeg : EuclideanSpace ℝ (Fin 2)}
    (hFpos : K.supportFace (InnerProductSpace.toDual ℝ _ w) = segment ℝ pPos qPos)
    (hpq_pos : ⟪pPos, perpVec2 w⟫ ≤ ⟪qPos, perpVec2 w⟫)
    (hFneg : K.supportFace (-InnerProductSpace.toDual ℝ _ w) = segment ℝ pNeg qNeg)
    (hpq_neg : ⟪pNeg, perpVec2 w⟫ ≤ ⟪qNeg, perpVec2 w⟫) :
    ⟪pNeg, perpVec2 w⟫ < ⟪qPos, perpVec2 w⟫ ∧
      ⟪pPos, perpVec2 w⟫ < ⟪qNeg, perpVec2 w⟫ := by
  classical
  let fw := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) w
  have rot_bound : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
      0 < sgn * (if sgn = 1 then ⟪qPos, perpVec2 w⟫ - ⟪pNeg, perpVec2 w⟫
        else ⟪pPos, perpVec2 w⟫ - ⟪qNeg, perpVec2 w⟫) := by
    intro sgn hsgn
    by_contra hle
    push Not at hle
    let v := sgn • perpVec2 w
    have hv_norm : ‖v‖ = 1 := by rcases hsgn with rfl | rfl <;> simp [v, hw]
    have hwv_orth : ⟪w, v⟫ = 0 := by simp [v, inner_smul_right]
    let cp := if sgn = 1 then qPos else pPos
    let cm := if sgn = 1 then pNeg else qNeg
    let S_out_pos := S.filter (fun s ↦ s ∉ K.supportFace fw)
    let S_out_neg := S.filter (fun s ↦ s ∉ K.supportFace (-fw))
    let M : ℝ := max (max 1 (‖cp‖ + ‖cm‖)) (S.sup' (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.coe_empty, convexHull_empty] at hS
      exact Set.not_nonempty_empty (hS ▸ K.nonempty)) (fun s ↦ ‖s‖))
    have hM_pos : 0 < M :=
      lt_of_lt_of_le one_pos ((le_max_left 1 _).trans (le_max_left _ _))
    have hcp_cm_le_M : ‖cp‖ + ‖cm‖ ≤ M :=
      (le_max_right 1 _).trans (le_max_left _ _)
    have hnorm_s_le : ∀ s ∈ S, ‖s‖ ≤ M := fun s hs ↦
      (Finset.le_sup' (fun x ↦ ‖x‖) hs).trans (le_max_right _ _)
    have gap_pos : ∃ δ₁ > 0, ∀ s ∈ S_out_pos, fw s + δ₁ ≤ K.supportFun fw := by
      by_cases hemp : S_out_pos = ∅
      · exact ⟨1, one_pos, fun s hs ↦ absurd hs (hemp ▸ Finset.notMem_empty s)⟩
      · obtain ⟨s₁, hs₁, hs₁_max⟩ :=
          S_out_pos.exists_max_image (fun s ↦ fw s) (Finset.nonempty_iff_ne_empty.mpr hemp)
        rcases Finset.mem_filter.mp hs₁ with ⟨hs₁S, hs₁_not⟩
        have hs₁K : s₁ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hS]
          exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
            (Finset.mem_coe.mpr hs₁S)
        have hlt : fw s₁ < K.supportFun fw :=
          lt_of_le_of_ne (K.apply_le_supportFun fw hs₁K)
            fun heq ↦ hs₁_not (K.mem_supportFace.mpr ⟨hs₁K, heq⟩)
        refine ⟨(K.supportFun fw - fw s₁) / 2, by linarith, fun s hs ↦ ?_⟩
        linarith [hs₁_max s hs]
    have gap_neg : ∃ δ₂ > 0, ∀ s ∈ S_out_neg, (-fw) s + δ₂ ≤ K.supportFun (-fw) := by
      by_cases hemp : S_out_neg = ∅
      · exact ⟨1, one_pos, fun s hs ↦ absurd hs (hemp ▸ Finset.notMem_empty s)⟩
      · obtain ⟨s₂, hs₂, hs₂_max⟩ :=
          S_out_neg.exists_max_image (fun s ↦ (-fw) s) (Finset.nonempty_iff_ne_empty.mpr hemp)
        rcases Finset.mem_filter.mp hs₂ with ⟨hs₂S, hs₂_not⟩
        have hs₂K : s₂ ∈ (K : Set (EuclideanSpace ℝ (Fin 2))) := by
          rw [← hS]
          exact subset_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))
            (Finset.mem_coe.mpr hs₂S)
        have hlt : (-fw) s₂ < K.supportFun (-fw) :=
          lt_of_le_of_ne (K.apply_le_supportFun (-fw) hs₂K)
            fun heq ↦ hs₂_not (K.mem_supportFace.mpr ⟨hs₂K, heq⟩)
        refine ⟨(K.supportFun (-fw) - (-fw) s₂) / 2, by linarith, fun s hs ↦ ?_⟩
        linarith [hs₂_max s hs]
    obtain ⟨δ₁, hδ₁, hgap₁⟩ := gap_pos
    obtain ⟨δ₂, hδ₂, hgap₂⟩ := gap_neg
    let δ := min δ₁ δ₂
    have hδ_pos : 0 < δ := lt_min hδ₁ hδ₂
    let θ : ℝ := min 1 (δ / (4 * M))
    have hθ_pos : 0 < θ := lt_min one_pos (div_pos hδ_pos (by positivity))
    have hθ_le_one : θ ≤ 1 := min_le_left _ _
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos
        (lt_of_le_of_lt hθ_le_one (by linarith [Real.pi_gt_three]))
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos θ := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_pos.le
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])
    have hcos_lt_one : Real.cos θ < 1 := by
      have hprod : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by
        linear_combination -Real.sin_sq_add_cos_sq θ
      have hpos1 : 0 < 1 - Real.cos θ :=
        pos_of_mul_pos_left (hprod.symm ▸ sq_pos_of_pos hsin_pos) (by linarith)
      linarith
    have hsin_le_θ : Real.sin θ ≤ θ := by
      have habs := Real.abs_sin_le_abs (x := θ)
      rwa [abs_of_pos hsin_pos, abs_of_pos hθ_pos] at habs
    have hθM : θ * (2 * M) ≤ δ / 2 := by
      have h2 : θ ≤ δ / (4 * M) := min_le_right _ _
      calc θ * (2 * M) ≤ (δ / (4 * M)) * (2 * M) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = δ / 2 := by field_simp [hM_pos.ne']; ring
    let wθ := Real.cos θ • w + Real.sin θ • v
    have hwθ_norm : ‖wθ‖ = 1 := by
      have hsq : ‖wθ‖ ^ 2 = 1 ^ 2 := by
        rw [one_pow, ← real_inner_self_eq_norm_sq]
        simp only [wθ, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hw, hv_norm, hwv_orth,
          real_inner_comm w v]
        linear_combination Real.sin_sq_add_cos_sq θ
      exact (sq_eq_sq₀ (norm_nonneg wθ) zero_le_one).mp hsq
    let fwθ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) wθ
    have hsup_pos_le :
        K.supportFun fwθ ≤ Real.cos θ * K.supportFun fw + Real.sin θ * ⟪cp, v⟫ := by
      refine K.supportFun_le_iff.mpr ?_
      have hsub : (K : Set _) ⊆
          {x | fwθ x ≤ Real.cos θ * K.supportFun fw + Real.sin θ * ⟪cp, v⟫} := by
        rw [← hS]
        refine convexHull_min (fun s hs ↦ ?_)
          ((convex_Iic _).linear_preimage fwθ.toLinearMap)
        have hexp : fwθ s = Real.cos θ * fw s + Real.sin θ * ⟪s, v⟫ := by
          simp only [fwθ, fw, wθ, InnerProductSpace.toDual_apply_apply, inner_add_left,
            inner_smul_left, RCLike.conj_to_real, real_inner_comm s v]
        change fwθ s ≤ Real.cos θ * K.supportFun fw + Real.sin θ * ⟪cp, v⟫
        rw [hexp]
        by_cases hsF : s ∈ K.supportFace fw
        · rw [(K.mem_supportFace.mp hsF).2]
          have hseg : s ∈ segment ℝ pPos qPos := hFpos ▸ hsF
          rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
          have hle_v : ⟪a • pPos + b • qPos, v⟫ ≤ ⟪cp, v⟫ := by
            rcases hsgn with rfl | rfl
            · simp only [cp, ↓reduceIte, v, one_smul, inner_add_left, inner_smul_left,
                RCLike.conj_to_real]
              have hid : ⟪qPos, perpVec2 w⟫ -
                  (a * ⟪pPos, perpVec2 w⟫ + b * ⟪qPos, perpVec2 w⟫) =
                  a * (⟪qPos, perpVec2 w⟫ - ⟪pPos, perpVec2 w⟫) +
                    (1 - (a + b)) * ⟪qPos, perpVec2 w⟫ := by ring
              rw [hab] at hid
              linarith [mul_nonneg ha (sub_nonneg.mpr hpq_pos)]
            · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
              simp only [cp, hne1, ↓reduceIte, v, neg_one_smul, inner_neg_right,
                inner_add_left, inner_smul_left, RCLike.conj_to_real]
              have hid : (a * ⟪pPos, perpVec2 w⟫ + b * ⟪qPos, perpVec2 w⟫) -
                  ⟪pPos, perpVec2 w⟫ =
                  b * (⟪qPos, perpVec2 w⟫ - ⟪pPos, perpVec2 w⟫) +
                    ((a + b) - 1) * ⟪pPos, perpVec2 w⟫ := by ring
              rw [hab] at hid
              linarith [mul_nonneg hb (sub_nonneg.mpr hpq_pos)]
          linarith [mul_le_mul_of_nonneg_left hle_v hsin_pos.le]
        · have hg := hgap₁ s (Finset.mem_filter.mpr ⟨hs, hsF⟩)
          have h1 : ⟪s, v⟫ - ⟪cp, v⟫ ≤ 2 * M := by
            rw [← inner_sub_left]
            calc ⟪s - cp, v⟫ ≤ |⟪s - cp, v⟫| := le_abs_self _
              _ ≤ ‖s - cp‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖s‖ + ‖cp‖) * 1 := by rw [hv_norm]; gcongr; exact norm_sub_le s cp
              _ ≤ 2 * M := by linarith [hnorm_s_le s hs, norm_nonneg cm]
          have hsin_diff : Real.sin θ * (⟪s, v⟫ - ⟪cp, v⟫) ≤ δ / 2 :=
            calc Real.sin θ * (⟪s, v⟫ - ⟪cp, v⟫)
              _ ≤ Real.sin θ * (2 * M) := mul_le_mul_of_nonneg_left h1 hsin_pos.le
              _ ≤ θ * (2 * M) := mul_le_mul_of_nonneg_right hsin_le_θ (by positivity)
              _ ≤ δ / 2 := hθM
          have hcos_gap : δ / 2 ≤ Real.cos θ * (K.supportFun fw - fw s) :=
            calc δ / 2 ≤ (1 / 2 : ℝ) * δ₁ := by linarith [min_le_left δ₁ δ₂]
              _ ≤ Real.cos θ * (K.supportFun fw - fw s) :=
                  mul_le_mul hcos_ge (by linarith) hδ₁.le (by linarith)
          linarith
      exact fun x hx ↦ hsub hx
    have hsup_neg_le :
        K.supportFun (-fwθ) ≤ Real.cos θ * K.supportFun (-fw) - Real.sin θ * ⟪cm, v⟫ := by
      refine K.supportFun_le_iff.mpr ?_
      have hsub : (K : Set _) ⊆
          {x | (-fwθ) x ≤ Real.cos θ * K.supportFun (-fw) - Real.sin θ * ⟪cm, v⟫} := by
        rw [← hS]
        refine convexHull_min (fun s hs ↦ ?_)
          ((convex_Iic _).linear_preimage (-fwθ).toLinearMap)
        have hexp : (-fwθ) s = Real.cos θ * (-fw) s - Real.sin θ * ⟪s, v⟫ := by
          simp only [fwθ, fw, wθ, neg_apply,
            InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
            RCLike.conj_to_real, real_inner_comm s v]
          ring
        change (-fwθ) s ≤ Real.cos θ * K.supportFun (-fw) - Real.sin θ * ⟪cm, v⟫
        rw [hexp]
        by_cases hsF : s ∈ K.supportFace (-fw)
        · rw [(K.mem_supportFace.mp hsF).2]
          have hseg : s ∈ segment ℝ pNeg qNeg := hFneg ▸ hsF
          rcases hseg with ⟨a, b, ha, hb, hab, rfl⟩
          have hge_v : ⟪cm, v⟫ ≤ ⟪a • pNeg + b • qNeg, v⟫ := by
            rcases hsgn with rfl | rfl
            · simp only [cm, ↓reduceIte, v, one_smul, inner_add_left, inner_smul_left,
                RCLike.conj_to_real]
              have hid : (a * ⟪pNeg, perpVec2 w⟫ + b * ⟪qNeg, perpVec2 w⟫) -
                  ⟪pNeg, perpVec2 w⟫ =
                  b * (⟪qNeg, perpVec2 w⟫ - ⟪pNeg, perpVec2 w⟫) +
                    ((a + b) - 1) * ⟪pNeg, perpVec2 w⟫ := by ring
              rw [hab] at hid
              linarith [mul_nonneg hb (sub_nonneg.mpr hpq_neg)]
            · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
              simp only [cm, hne1, ↓reduceIte, v, neg_one_smul, inner_neg_right,
                inner_add_left, inner_smul_left, RCLike.conj_to_real]
              have hid : ⟪qNeg, perpVec2 w⟫ -
                  (a * ⟪pNeg, perpVec2 w⟫ + b * ⟪qNeg, perpVec2 w⟫) =
                  a * (⟪qNeg, perpVec2 w⟫ - ⟪pNeg, perpVec2 w⟫) +
                    (1 - (a + b)) * ⟪qNeg, perpVec2 w⟫ := by ring
              rw [hab] at hid
              linarith [mul_nonneg ha (sub_nonneg.mpr hpq_neg)]
          linarith [mul_le_mul_of_nonneg_left hge_v hsin_pos.le]
        · have hg := hgap₂ s (Finset.mem_filter.mpr ⟨hs, hsF⟩)
          have h1 : ⟪cm, v⟫ - ⟪s, v⟫ ≤ 2 * M := by
            rw [← inner_sub_left]
            calc ⟪cm - s, v⟫ ≤ |⟪cm - s, v⟫| := le_abs_self _
              _ ≤ ‖cm - s‖ * ‖v‖ := abs_real_inner_le_norm _ _
              _ ≤ (‖cm‖ + ‖s‖) * 1 := by rw [hv_norm]; gcongr; exact norm_sub_le cm s
              _ ≤ 2 * M := by linarith [hnorm_s_le s hs, norm_nonneg cp]
          have hsin_diff : Real.sin θ * (⟪cm, v⟫ - ⟪s, v⟫) ≤ δ / 2 :=
            calc Real.sin θ * (⟪cm, v⟫ - ⟪s, v⟫)
              _ ≤ Real.sin θ * (2 * M) := mul_le_mul_of_nonneg_left h1 hsin_pos.le
              _ ≤ θ * (2 * M) := mul_le_mul_of_nonneg_right hsin_le_θ (by positivity)
              _ ≤ δ / 2 := hθM
          have hcos_gap : δ / 2 ≤ Real.cos θ * (K.supportFun (-fw) - (-fw) s) :=
            calc δ / 2 ≤ (1 / 2 : ℝ) * δ₂ := by linarith [min_le_right δ₁ δ₂]
              _ ≤ Real.cos θ * (K.supportFun (-fw) - (-fw) s) :=
                  mul_le_mul hcos_ge (by linarith) hδ₂.le (by linarith)
          linarith
      exact fun x hx ↦ hsub hx
    have hcp_cm_nonpos : ⟪cp, v⟫ - ⟪cm, v⟫ ≤ 0 := by
      rcases hsgn with rfl | rfl
      · simp only [↓reduceIte, one_mul] at hle
        simp only [cp, cm, ↓reduceIte, v, one_smul]
        linarith
      · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
        simp only [hne1, ↓reduceIte] at hle
        simp only [cp, cm, hne1, ↓reduceIte, v, neg_one_smul, inner_neg_right]
        linarith
    have hwidth_lt : K.width fwθ < minimumWidth K := by
      rw [K.width_def]
      have hw0 : K.supportFun fw + K.supportFun (-fw) = minimumWidth K := by
        rwa [← K.width_def]
      have hcomb_w :
          Real.cos θ * K.supportFun fw + Real.sin θ * ⟪cp, v⟫ +
              (Real.cos θ * K.supportFun (-fw) - Real.sin θ * ⟪cm, v⟫) =
            Real.cos θ * minimumWidth K + Real.sin θ * (⟪cp, v⟫ - ⟪cm, v⟫) := by
        linear_combination Real.cos θ * hw0
      have hc_w : Real.cos θ * minimumWidth K < minimumWidth K := by
        simpa using mul_lt_mul_of_pos_right hcos_lt_one hw_pos
      have hs_w : Real.sin θ * (⟪cp, v⟫ - ⟪cm, v⟫) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hsin_pos.le hcp_cm_nonpos
      linarith
    have hw_ge : minimumWidth K ≤ K.width fwθ :=
      minimumWidth_le_width_of_norm_eq_one K (by rw [LinearIsometryEquiv.norm_map, hwθ_norm])
    linarith
  have hpos1 := rot_bound 1 (Or.inl rfl)
  have hpos2 := rot_bound (-1) (Or.inr rfl)
  simp only [↓reduceIte, one_mul] at hpos1
  have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
  simp only [hne1, ↓reduceIte] at hpos2
  exact ⟨by linarith, by linarith⟩

/-- **Houle--Toussaint Planar Polytope Minimum-Width Theorem**: for every planar convex polytope
`K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2))` with `(interior (K : Set _)).Nonempty`, there
exist a unit vector `n` (`‖n‖ = 1`) realizing
`K.width (InnerProductSpace.toDual ℝ _ n) = minimumWidth K`, distinct extreme points `a ≠ b`
spanning `K.supportFace (-InnerProductSpace.toDual ℝ _ n) = segment ℝ a b`, and extreme points
`c, d ∈ (K : Set _).extremePoints ℝ` spanning
`K.supportFace (InnerProductSpace.toDual ℝ _ n) = segment ℝ c d` such that:
1. Either `c = d` (a unique opposite vertex) and its orthogonal projection
   `q = c - minimumWidth K • n` lies **strictly inside `openSegment ℝ a b`**; or
2. `c ≠ d` (parallel opposite supporting edges `segment ℝ a b` and `segment ℝ c d`), at least one
   vertex among `{a, b, c, d}` projects orthogonally onto the opposite closed edge, and there exist
   interior points `p ∈ openSegment ℝ a b` and `q ∈ openSegment ℝ c d` with
   `q - p = minimumWidth K • n` and `dist q p = minimumWidth K`. -/
theorem exists_flush_edge_and_projecting_vertex_minimumWidth
    (K : _root_.ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hpoly : Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    ∃ (n a b c d : EuclideanSpace ℝ (Fin 2)),
      ‖n‖ = 1 ∧
      K.width (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n) = minimumWidth K ∧
      a ∈ (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
      b ∈ (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧ a ≠ b ∧
      K.supportFace (-InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n) = segment ℝ a b ∧
      c ∈ (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
      d ∈ (K : Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ ∧
      K.supportFace (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n) = segment ℝ c d ∧
      ((c = d ∧ c - minimumWidth K • n ∈ openSegment ℝ a b) ∨
        (c ≠ d ∧
          ((c - minimumWidth K • n ∈ segment ℝ a b ∨ a + minimumWidth K • n ∈ segment ℝ c d) ∧
            ∃ p ∈ openSegment ℝ a b, ∃ q ∈ openSegment ℝ c d,
              q - p = minimumWidth K • n ∧ dist q p = minimumWidth K))) := by
  classical
  have hw_pos : 0 < minimumWidth K := minimumWidth_pos_of_interior_nonempty hint
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  obtain ⟨u₀, hu₀_norm, hu₀_w⟩ := exists_unit_width_eq_minimumWidth K
  obtain ⟨c₀, d₀, hc₀_ext, hd₀_ext, hFpos₀, hcd₀, _⟩ :=
    exists_supportFace_segment_endpoints K hu₀_norm
  obtain ⟨b₀, a₀, hb₀_ext, ha₀_ext, hFneg₀', hba₀, _⟩ :=
    exists_supportFace_segment_endpoints K (w := -u₀) (by rw [norm_neg, hu₀_norm])
  -- Rewrite `-toDual u₀ = toDual (-u₀)` and `perpVec2 (-u₀) = -perpVec2 u₀`
  have hdual_neg : -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u₀ =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-u₀) := by
    ext z; simp
  have hperp_neg : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z, perpVec2 (-u₀)⟫ = -⟪z, perpVec2 u₀⟫ := by
    intro z
    have hp : perpVec2 (-u₀) = -perpVec2 u₀ := by ext i; fin_cases i <;> simp [perpVec2]
    rw [hp, inner_neg_right]
  have hab₀ : ⟪a₀, perpVec2 u₀⟫ ≤ ⟪b₀, perpVec2 u₀⟫ := by
    rw [hperp_neg, hperp_neg] at hba₀; linarith
  have hFneg₀ : K.supportFace (-InnerProductSpace.toDual ℝ _ u₀) = segment ℝ a₀ b₀ := by
    rw [hdual_neg, hFneg₀', segment_symm]
  obtain ⟨hov1, hov2⟩ := strict_overlap_of_width_eq_minimumWidth K hw_pos hS hu₀_norm hu₀_w
    hFpos₀ hcd₀ hFneg₀ hab₀
  -- At least one of `a₀ ≠ b₀` or `c₀ ≠ d₀` holds!
  have hnot_both_eq : ¬ (a₀ = b₀ ∧ c₀ = d₀) := by
    rintro ⟨rfl, rfl⟩
    linarith
  -- Helper that packages the conclusion once we have `(n, a, b, c, d)` with `a ≠ b`!
  have build_from_oriented :
      ∀ (n a b c d : EuclideanSpace ℝ (Fin 2)),
        ‖n‖ = 1 →
        K.width (InnerProductSpace.toDual ℝ _ n) = minimumWidth K →
        a ∈ (K : Set _).extremePoints ℝ → b ∈ (K : Set _).extremePoints ℝ → a ≠ b →
        K.supportFace (-InnerProductSpace.toDual ℝ _ n) = segment ℝ a b →
        ⟪a, perpVec2 n⟫ ≤ ⟪b, perpVec2 n⟫ →
        c ∈ (K : Set _).extremePoints ℝ → d ∈ (K : Set _).extremePoints ℝ →
        K.supportFace (InnerProductSpace.toDual ℝ _ n) = segment ℝ c d →
        ⟪c, perpVec2 n⟫ ≤ ⟪d, perpVec2 n⟫ →
        ⟪a, perpVec2 n⟫ < ⟪d, perpVec2 n⟫ →
        ⟪c, perpVec2 n⟫ < ⟪b, perpVec2 n⟫ →
        ((c = d ∧ c - minimumWidth K • n ∈ openSegment ℝ a b) ∨
          (c ≠ d ∧
            ((c - minimumWidth K • n ∈ segment ℝ a b ∨ a + minimumWidth K • n ∈ segment ℝ c d) ∧
              ∃ p ∈ openSegment ℝ a b, ∃ q ∈ openSegment ℝ c d,
                q - p = minimumWidth K • n ∧ dist q p = minimumWidth K))) := by
    intro n a b c d hn hwn ha hb hab hFn hab_le hc hd hFp hcd_le had hcb
    let fn := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) n
    have haF : a ∈ K.supportFace (-fn) := hFn ▸ left_mem_segment ℝ a b
    have hbF : b ∈ K.supportFace (-fn) := hFn ▸ right_mem_segment ℝ a b
    have hcF : c ∈ K.supportFace fn := hFp ▸ left_mem_segment ℝ c d
    have hdF : d ∈ K.supportFace fn := hFp ▸ right_mem_segment ℝ c d
    have h_inner_pos : ∀ z ∈ segment ℝ c d, ⟪z, n⟫ = K.supportFun fn := by
      intro z hz
      have hzF : z ∈ K.supportFace fn := hFp ▸ hz
      simpa only [fn, InnerProductSpace.toDual_apply_apply, real_inner_comm _ n] using
        (K.mem_supportFace.mp hzF).2
    have h_inner_neg : ∀ z ∈ segment ℝ a b, ⟪z, n⟫ = -K.supportFun (-fn) := by
      intro z hz
      have hzF : z ∈ K.supportFace (-fn) := hFn ▸ hz
      have h1 : (-fn) z = K.supportFun (-fn) := (K.mem_supportFace.mp hzF).2
      simp only [fn, neg_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm _ n] at h1
      linarith
    have hab_strict : ⟪a, perpVec2 n⟫ < ⟪b, perpVec2 n⟫ := by
      refine lt_of_le_of_ne hab_le fun heq ↦ hab ?_
      exact eq_of_inner_unit_and_perpVec2 hn
        ((h_inner_neg a (left_mem_segment ℝ a b)).trans
          (h_inner_neg b (right_mem_segment ℝ a b)).symm) heq
    have pt_on_ab : ∀ α : ℝ, ⟪a, perpVec2 n⟫ ≤ α → α ≤ ⟪b, perpVec2 n⟫ →
        ∃ p ∈ segment ℝ a b, ⟪p, perpVec2 n⟫ = α ∧
          (⟪a, perpVec2 n⟫ < α → α < ⟪b, perpVec2 n⟫ → p ∈ openSegment ℝ a b) := by
      intro α hα1 hα2
      let t := (α - ⟪a, perpVec2 n⟫) / (⟪b, perpVec2 n⟫ - ⟪a, perpVec2 n⟫)
      have hden : 0 < ⟪b, perpVec2 n⟫ - ⟪a, perpVec2 n⟫ := sub_pos.mpr hab_strict
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα1) hden.le
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hα2 _)
      let p := (1 - t) • a + t • b
      have hp_seg : p ∈ segment ℝ a b := ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩
      have hp_perp : ⟪p, perpVec2 n⟫ = α := by
        simp only [p, inner_add_left, inner_smul_left, RCLike.conj_to_real]
        dsimp [t]
        field_simp [hden.ne']
        ring
      refine ⟨p, hp_seg, hp_perp, fun hs1 hs2 ↦ ?_⟩
      have ht0_s : 0 < t := div_pos (sub_pos.mpr hs1) hden
      have ht1_s : t < 1 := (div_lt_one hden).mpr (sub_lt_sub_right hs2 _)
      exact ⟨1 - t, t, sub_pos.mpr ht1_s, ht0_s, by ring, rfl⟩
    by_cases hcd_eq : c = d
    · left
      refine ⟨hcd_eq, ?_⟩
      subst hcd_eq
      obtain ⟨p, hp_seg, hp_perp, hp_open⟩ := pt_on_ab ⟪c, perpVec2 n⟫ had.le hcb.le
      have hp_os : p ∈ openSegment ℝ a b := hp_open had hcb
      have hp_eq : c - minimumWidth K • n = p := by
        apply eq_of_inner_unit_and_perpVec2 hn
        · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
            hn, one_pow, mul_one, h_inner_pos c (left_mem_segment ℝ c c),
            h_inner_neg p hp_seg, ← hwn, K.width_def]
          ring
        · rw [inner_sub_left, inner_smul_left, inner_self_perpVec2, mul_zero, sub_zero, hp_perp]
      exact hp_eq ▸ hp_os
    · right
      have hcd_strict : ⟪c, perpVec2 n⟫ < ⟪d, perpVec2 n⟫ := by
        refine lt_of_le_of_ne hcd_le fun heq ↦ hcd_eq ?_
        exact eq_of_inner_unit_and_perpVec2 hn
          ((h_inner_pos c (left_mem_segment ℝ c d)).trans
            (h_inner_pos d (right_mem_segment ℝ c d)).symm) heq
      have pt_on_cd : ∀ α : ℝ, ⟪c, perpVec2 n⟫ ≤ α → α ≤ ⟪d, perpVec2 n⟫ →
          ∃ q ∈ segment ℝ c d, ⟪q, perpVec2 n⟫ = α ∧
            (⟪c, perpVec2 n⟫ < α → α < ⟪d, perpVec2 n⟫ → q ∈ openSegment ℝ c d) := by
        intro α hα1 hα2
        let t := (α - ⟪c, perpVec2 n⟫) / (⟪d, perpVec2 n⟫ - ⟪c, perpVec2 n⟫)
        have hden : 0 < ⟪d, perpVec2 n⟫ - ⟪c, perpVec2 n⟫ := sub_pos.mpr hcd_strict
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα1) hden.le
        have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right hα2 _)
        let q := (1 - t) • c + t • d
        have hq_seg : q ∈ segment ℝ c d := ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, rfl⟩
        have hq_perp : ⟪q, perpVec2 n⟫ = α := by
          simp only [q, inner_add_left, inner_smul_left, RCLike.conj_to_real]
          dsimp [t]
          field_simp [hden.ne']
          ring
        refine ⟨q, hq_seg, hq_perp, fun hs1 hs2 ↦ ?_⟩
        exact ⟨1 - t, t, sub_pos.mpr ((div_lt_one hden).mpr (sub_lt_sub_right hs2 _)),
          div_pos (sub_pos.mpr hs1) hden, by ring, rfl⟩
      refine ⟨hcd_eq, ?_, ?_⟩
      · rcases le_total ⟪a, perpVec2 n⟫ ⟪c, perpVec2 n⟫ with hac | hca
        · left
          obtain ⟨p, hp_seg, hp_perp, _⟩ := pt_on_ab ⟪c, perpVec2 n⟫ hac hcb.le
          have hp_eq : c - minimumWidth K • n = p := by
            apply eq_of_inner_unit_and_perpVec2 hn
            · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
                real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
                h_inner_pos c (left_mem_segment ℝ c d), h_inner_neg p hp_seg, ← hwn, K.width_def]
              ring
            · rw [inner_sub_left, inner_smul_left, inner_self_perpVec2, mul_zero, sub_zero, hp_perp]
          exact hp_eq ▸ hp_seg
        · right
          obtain ⟨q, hq_seg, hq_perp, _⟩ := pt_on_cd ⟪a, perpVec2 n⟫ hca had.le
          have hq_eq : a + minimumWidth K • n = q := by
            apply eq_of_inner_unit_and_perpVec2 hn
            · rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
                real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
                h_inner_neg a (left_mem_segment ℝ a b), h_inner_pos q hq_seg, ← hwn, K.width_def]
              ring
            · rw [inner_add_left, inner_smul_left, inner_self_perpVec2, mul_zero, add_zero, hq_perp]
          exact hq_eq ▸ hq_seg
      · set lo := max ⟪a, perpVec2 n⟫ ⟪c, perpVec2 n⟫
        set hi := min ⟪b, perpVec2 n⟫ ⟪d, perpVec2 n⟫
        have hlo_lt_hi : lo < hi := max_lt (lt_min hab_strict had) (lt_min hcb hcd_strict)
        let mid := (lo + hi) / 2
        have hlo_mid : lo < mid := by change lo < (lo + hi) / 2; linarith
        have hmid_hi : mid < hi := by change (lo + hi) / 2 < hi; linarith
        have ha_lt_mid : ⟪a, perpVec2 n⟫ < mid := lt_of_le_of_lt (le_max_left _ _) hlo_mid
        have hmid_lt_b : mid < ⟪b, perpVec2 n⟫ := lt_of_lt_of_le hmid_hi (min_le_left _ _)
        have hc_lt_mid : ⟪c, perpVec2 n⟫ < mid := lt_of_le_of_lt (le_max_right _ _) hlo_mid
        have hmid_lt_d : mid < ⟪d, perpVec2 n⟫ := lt_of_lt_of_le hmid_hi (min_le_right _ _)
        obtain ⟨p, hp_seg, hp_perp, hp_open⟩ := pt_on_ab mid ha_lt_mid.le hmid_lt_b.le
        obtain ⟨q, hq_seg, hq_perp, hq_open⟩ := pt_on_cd mid hc_lt_mid.le hmid_lt_d.le
        have hqp : q - p = minimumWidth K • n := by
          apply eq_of_inner_unit_and_perpVec2 hn
          · rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real,
              real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
              h_inner_pos q hq_seg, h_inner_neg p hp_seg, ← hwn, K.width_def]
            ring
          · rw [inner_sub_left, hp_perp, hq_perp, sub_self, inner_smul_left, inner_self_perpVec2,
              mul_zero]
        refine ⟨p, hp_open ha_lt_mid hmid_lt_b, q, hq_open hc_lt_mid hmid_lt_d, hqp, ?_⟩
        rw [dist_eq_norm, hqp, norm_smul, hn, mul_one, Real.norm_of_nonneg hw_pos.le]
  by_cases hab₀_ne : a₀ ≠ b₀
  · exact ⟨u₀, a₀, b₀, c₀, d₀, hu₀_norm, hu₀_w, ha₀_ext, hb₀_ext, hab₀_ne, hFneg₀,
      hc₀_ext, hd₀_ext, hFpos₀,
      build_from_oriented u₀ a₀ b₀ c₀ d₀ hu₀_norm hu₀_w ha₀_ext hb₀_ext hab₀_ne hFneg₀ hab₀
        hc₀_ext hd₀_ext hFpos₀ hcd₀ hov1 hov2⟩
  · push Not at hab₀_ne
    have hcd₀_ne : c₀ ≠ d₀ := fun h ↦ hnot_both_eq ⟨hab₀_ne, h⟩
    have hw_neg : K.width (InnerProductSpace.toDual ℝ _ (-u₀)) = minimumWidth K := by
      rw [← hdual_neg, K.width_def, neg_neg, add_comm, ← K.width_def, hu₀_w]
    have hFn_flip : K.supportFace (-InnerProductSpace.toDual ℝ _ (-u₀)) = segment ℝ d₀ c₀ := by
      rw [← hdual_neg, neg_neg, hFpos₀, segment_symm]
    have hFp_flip : K.supportFace (InnerProductSpace.toDual ℝ _ (-u₀)) = segment ℝ b₀ a₀ := by
      rw [← hdual_neg, hFneg₀, segment_symm]
    have hdc_perp : ⟪d₀, perpVec2 (-u₀)⟫ ≤ ⟪c₀, perpVec2 (-u₀)⟫ := by
      rw [hperp_neg, hperp_neg]; linarith
    have hba_perp : ⟪b₀, perpVec2 (-u₀)⟫ ≤ ⟪a₀, perpVec2 (-u₀)⟫ := by
      rw [hperp_neg, hperp_neg]; linarith
    have hov1_flip : ⟪d₀, perpVec2 (-u₀)⟫ < ⟪a₀, perpVec2 (-u₀)⟫ := by
      rw [hperp_neg, hperp_neg]; linarith
    have hov2_flip : ⟪b₀, perpVec2 (-u₀)⟫ < ⟪c₀, perpVec2 (-u₀)⟫ := by
      rw [hperp_neg, hperp_neg]; linarith
    exact ⟨-u₀, d₀, c₀, b₀, a₀, by rw [norm_neg, hu₀_norm], hw_neg,
      hd₀_ext, hc₀_ext, hcd₀_ne.symm, hFn_flip, hb₀_ext, ha₀_ext, hFp_flip,
      build_from_oriented (-u₀) d₀ c₀ b₀ a₀ (by rw [norm_neg, hu₀_norm]) hw_neg
        hd₀_ext hc₀_ext hcd₀_ne.symm hFn_flip hdc_perp hb₀_ext ha₀_ext hFp_flip hba_perp
        hov1_flip hov2_flip⟩

end PlanarPolytopeWidth

end PaperLib.ConvexBody
