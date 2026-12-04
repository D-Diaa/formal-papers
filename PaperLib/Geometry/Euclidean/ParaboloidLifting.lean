module

public import PaperLib.Analysis.QuantitativeRectifiability.Basic
public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Geometry.Euclidean.Sphere.Basic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Paraboloid Lifting, Lower Polytope Facets, and Cosphericality

This module develops the parabolic lifting map $x \mapsto (x, \|x\|^2)$ from $\mathbb{R}^d$ into
$\mathbb{R}^{d+1}$ on `EuclideanSpace ℝ`, its inner-product and squared-distance identities, affine
full-dimensionality of non-cospherical lifted sets, lower-facet containment for faces supported in
downward directions, and cosphericality of vertices lying on non-vertical facets.

## Main declarations

* `EuclideanSpace.paraboloidLift`, `EuclideanSpace.paraboloidLift_def`,
  `EuclideanSpace.paraboloidLift_castSucc`, `EuclideanSpace.paraboloidLift_last`,
  `EuclideanSpace.initCoords_paraboloidLift`, `EuclideanSpace.paraboloidLift_injective`:
  the paraboloid lifting map $x \mapsto (x, \|x\|^2)$ built on `EuclideanSpace.snocCoords`.
* `EuclideanSpace.inner_snocCoords`, `EuclideanSpace.inner_paraboloidLift_snocCoords`,
  `EuclideanSpace.inner_paraboloidLift_two_smul_neg_one`:
  inner-product calculus relating lifted linear functionals to squared Euclidean distances.
* `EuclideanSpace.dist_sq_eq_of_inner_paraboloidLift_eq`,
  `EuclideanSpace.dist_sq_ge_of_inner_paraboloidLift_le`,
  `EuclideanSpace.cospherical_of_forall_inner_paraboloidLift_eq`:
  non-vertical supporting hyperplanes correspond to spheres in $\mathbb{R}^d$.
* `EuclideanSpace.affineSpan_paraboloidLift_eq_top`,
  `EuclideanSpace.interior_convexHull_paraboloidLift_nonempty`:
  full affine span and nonempty interior of lifted non-cospherical affinely spanning sets.
* `EuclideanSpace.exists_lowerFacet_superset_supportFaceSet`,
  `EuclideanSpace.cospherical_preimage_paraboloidLift_of_lowerFacet`:
  every downward-supported face of a full-dimensional polytope in $\mathbb{R}^{d+1}$ is contained
  in a facet with strictly negative last normal coordinate, whose lifted preimage is cospherical.
* `EuclideanSpace.affineSpan_paraboloidLift_fin_one_witness`,
  `EuclideanSpace.affineSpan_paraboloidLift_fin_one_cospherical_ne_top`:
  one-dimensional non-cospherical full-span witness and cospherical hyperplane degeneracy witness.
-/

open scoped RealInnerProductSpace

public section

namespace EuclideanSpace

section ParaboloidLift

variable {d : ℕ}

/-- The **paraboloid lifting map** $x \mapsto (x, \|x\|^2)$ from
`EuclideanSpace ℝ (Fin d)` to `EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] noncomputable def paraboloidLift (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  x.snocCoords (‖x‖ ^ 2)

/-- Definitional unfolding of `EuclideanSpace.paraboloidLift`. -/
theorem paraboloidLift_def (x : EuclideanSpace ℝ (Fin d)) :
    paraboloidLift x = x.snocCoords (‖x‖ ^ 2) :=
  rfl

/-- Horizontal coordinates of `EuclideanSpace.paraboloidLift x`. -/
@[simp, grind =]
theorem paraboloidLift_castSucc (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    paraboloidLift x i.castSucc = x i :=
  snocCoords_castSucc x (‖x‖ ^ 2) i

/-- Vertical (last) coordinate of `EuclideanSpace.paraboloidLift x`. -/
@[simp, grind =]
theorem paraboloidLift_last (x : EuclideanSpace ℝ (Fin d)) :
    paraboloidLift x (Fin.last d) = ‖x‖ ^ 2 :=
  snocCoords_last x (‖x‖ ^ 2)

/-- Projecting `EuclideanSpace.paraboloidLift x` onto its first `d` coordinates recovers `x`. -/
@[simp, grind =]
theorem initCoords_paraboloidLift (x : EuclideanSpace ℝ (Fin d)) :
    (paraboloidLift x).initCoords = x :=
  initCoords_snocCoords x (‖x‖ ^ 2)

/-- `EuclideanSpace.paraboloidLift` is injective. -/
theorem paraboloidLift_injective : Function.Injective (paraboloidLift (d := d)) := by
  intro x y h
  have h' := congrArg initCoords h
  simpa only [initCoords_paraboloidLift] using h'

/-- Inner product decomposition along `EuclideanSpace.snocCoords`. -/
theorem inner_snocCoords (x y : EuclideanSpace ℝ (Fin d)) (t s : ℝ) :
    ⟪x.snocCoords t, y.snocCoords s⟫ = ⟪x, y⟫ + t * s := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, snocCoords_castSucc, snocCoords_last]
  rw [mul_comm s t]

/-- Inner product of `EuclideanSpace.paraboloidLift x` with an arbitrary vector
`v : EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem inner_paraboloidLift_snocCoords (x : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪paraboloidLift x, v⟫ = ⟪x, v.initCoords⟫ + ‖x‖ ^ 2 * v (Fin.last d) := by
  conv_lhs => rw [← snocCoords_initCoords_last v, paraboloidLift_def]
  exact inner_snocCoords x v.initCoords (‖x‖ ^ 2) (v (Fin.last d))

/-- Lifting characterization of Euclidean spheres and empty-ball inequalities via
`((2 : ℝ) • c, -1)`: $\langle (x, \|x\|^2), (2c, -1) \rangle = \|c\|^2 - \mathrm{dist}(x, c)^2$. -/
theorem inner_paraboloidLift_two_smul_neg_one (x c : EuclideanSpace ℝ (Fin d)) :
    ⟪paraboloidLift x, ((2 : ℝ) • c).snocCoords (-1)⟫ = ‖c‖ ^ 2 - dist x c ^ 2 := by
  rw [paraboloidLift_def, inner_snocCoords, dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
  ring

/-- On a non-vertical hyperplane $\langle (x, \|x\|^2), v \rangle = \alpha$ with
$v_{\mathrm{last}} \ne 0$, squared distance to $c = -(2 v_{\mathrm{last}})^{-1} v_{\mathrm{init}}$
is constant. -/
theorem dist_sq_eq_of_inner_paraboloidLift_eq {x : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin (d + 1))} {α : ℝ} (hv : v (Fin.last d) ≠ 0)
    (hx : ⟪paraboloidLift x, v⟫ = α) :
    let c : EuclideanSpace ℝ (Fin d) := (-(2 * v (Fin.last d)))⁻¹ • v.initCoords
    dist x c ^ 2 = ‖c‖ ^ 2 + α / v (Fin.last d) := by
  intro c
  rw [inner_paraboloidLift_snocCoords] at hx
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
  have hc_coeff : 2 * ((-(2 * v (Fin.last d)))⁻¹ * ⟪x, v.initCoords⟫) =
      -(⟪x, v.initCoords⟫ / v (Fin.last d)) := by
    field_simp [hv]
  have hdiv : ⟪x, v.initCoords⟫ / v (Fin.last d) + ‖x‖ ^ 2 = α / v (Fin.last d) := by
    field_simp [hv]
    linarith
  linarith

/-- If $v_{\mathrm{last}} < 0$ and $\langle (x, \|x\|^2), v \rangle \le \alpha$, then
$\mathrm{dist}(x, c)^2 \ge \|c\|^2 + \alpha / v_{\mathrm{last}}$. -/
theorem dist_sq_ge_of_inner_paraboloidLift_le {x : EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin (d + 1))} {α : ℝ} (hv : v (Fin.last d) < 0)
    (hx : ⟪paraboloidLift x, v⟫ ≤ α) :
    let c : EuclideanSpace ℝ (Fin d) := (-(2 * v (Fin.last d)))⁻¹ • v.initCoords
    ‖c‖ ^ 2 + α / v (Fin.last d) ≤ dist x c ^ 2 := by
  intro c
  rw [inner_paraboloidLift_snocCoords] at hx
  rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
  have hvne : v (Fin.last d) ≠ 0 := hv.ne
  have hc_coeff : 2 * ((-(2 * v (Fin.last d)))⁻¹ * ⟪x, v.initCoords⟫) =
      -(⟪x, v.initCoords⟫ / v (Fin.last d)) := by
    field_simp [hvne]
  have hnonneg : 0 ≤ α - (⟪x, v.initCoords⟫ + ‖x‖ ^ 2 * v (Fin.last d)) := sub_nonneg.mpr hx
  have hnonpos : (α - (⟪x, v.initCoords⟫ + ‖x‖ ^ 2 * v (Fin.last d))) / v (Fin.last d) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos hnonneg hv.le
  have hsplit : (α - (⟪x, v.initCoords⟫ + ‖x‖ ^ 2 * v (Fin.last d))) / v (Fin.last d) =
      α / v (Fin.last d) - (⟪x, v.initCoords⟫ / v (Fin.last d) + ‖x‖ ^ 2) := by
    field_simp [hvne]
  linarith

/-- Any subset of $\mathbb{R}^d$ whose parabolic lift lies in a non-vertical hyperplane
$\langle \cdot, v \rangle = \alpha$ ($v_{\mathrm{last}} \ne 0$) is cospherical. -/
theorem cospherical_of_forall_inner_paraboloidLift_eq {T : Set (EuclideanSpace ℝ (Fin d))}
    {v : EuclideanSpace ℝ (Fin (d + 1))} {α : ℝ} (hv : v (Fin.last d) ≠ 0)
    (hT : ∀ x ∈ T, ⟪paraboloidLift x, v⟫ = α) :
    EuclideanGeometry.Cospherical T := by
  rw [EuclideanGeometry.cospherical_def]
  rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  · let c : EuclideanSpace ℝ (Fin d) := (-(2 * v (Fin.last d)))⁻¹ • v.initCoords
    let r : ℝ := dist x₀ c
    refine ⟨c, r, fun x hx ↦ ?_⟩
    have hsq : dist x c ^ 2 = dist x₀ c ^ 2 := by
      rw [dist_sq_eq_of_inner_paraboloidLift_eq hv (hT x hx),
        dist_sq_eq_of_inner_paraboloidLift_eq hv (hT x₀ hx₀)]
    have h1 : 0 ≤ dist x c := dist_nonneg
    have h2 : 0 ≤ r := dist_nonneg
    nlinarith [show dist x c ^ 2 = r ^ 2 from hsq]

end ParaboloidLift

section AffineSpanAndLowerFacets

variable {d : ℕ}

/-- If $S \subseteq \mathbb{R}^d$ affinely spans $\mathbb{R}^d$ and is not cospherical, then its
parabolic lift `paraboloidLift '' S` affinely spans $\mathbb{R}^{d+1}$. -/
theorem affineSpan_paraboloidLift_eq_top {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_span : affineSpan ℝ S = ⊤) (hS_not_cosph : ¬ EuclideanGeometry.Cospherical S) :
    affineSpan ℝ (paraboloidLift '' S) = ⊤ := by
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h] at hS_span
    simp only [AffineSubspace.span_empty] at hS_span
    exact bot_ne_top hS_span
  obtain ⟨x₀, hx₀⟩ := hS_ne
  by_contra hne_top
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    affineSpan ℝ (paraboloidLift '' S)
  have hH_dir_lt : H.direction < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun htop ↦ hne_top ?_
    have hx₀_lift : paraboloidLift x₀ ∈ (paraboloidLift '' S) := ⟨x₀, hx₀, rfl⟩
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨paraboloidLift x₀, subset_affineSpan ℝ (paraboloidLift '' S) hx₀_lift⟩).mp htop
  have horth_ne : H.directionᗮ ≠ ⊥ := by
    intro hbot
    have hsum := Submodule.finrank_add_finrank_orthogonal H.direction
    rw [hbot, finrank_bot, add_zero] at hsum
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_dir_lt
    rw [finrank_top] at hlt
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
  let α : ℝ := ⟪paraboloidLift x₀, w⟫
  have hw_eq : ∀ x ∈ S, ⟪paraboloidLift x, w⟫ = α := by
    intro x hx
    have hsub : paraboloidLift x - paraboloidLift x₀ ∈ H.direction := by
      rw [← vsub_eq_sub, direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx₀)
    have horth : ⟪paraboloidLift x - paraboloidLift x₀, w⟫ = 0 :=
      (Submodule.mem_orthogonal H.direction w).mp hw_mem _ hsub
    rw [inner_sub_left] at horth
    linarith
  by_cases hw_last : w (Fin.last d) = 0
  · have hinit_ne : w.initCoords ≠ 0 := by
      intro h0
      apply hw_ne
      rw [← snocCoords_initCoords_last w, h0, hw_last, snocCoords_zero_zero]
    have hinit_eq : ∀ x ∈ S, ⟪x, w.initCoords⟫ = α := by
      intro x hx
      have h := hw_eq x hx
      rw [inner_paraboloidLift_snocCoords, hw_last, mul_zero, add_zero] at h
      exact h
    have hvs_top : vectorSpan ℝ S = ⊤ :=
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ ⟨x₀, hx₀⟩).mp
        hS_span
    have hinit_orth : w.initCoords ∈ (vectorSpan ℝ S)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [vectorSpan_def] at hu
      refine Submodule.span_induction (p := fun u _ ↦ ⟪u, w.initCoords⟫ = 0) ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
        (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hu
      rintro _ ⟨a, ha, b, hb, rfl⟩
      dsimp only
      rw [vsub_eq_sub, inner_sub_left, hinit_eq a ha, hinit_eq b hb, sub_self]
    rw [hvs_top, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hinit_orth
    exact hinit_ne hinit_orth
  · exact hS_not_cosph (cospherical_of_forall_inner_paraboloidLift_eq hw_last hw_eq)

/-- If $S \subseteq \mathbb{R}^d$ affinely spans $\mathbb{R}^d$ and is not cospherical, then
$\mathrm{conv}(\mathrm{paraboloidLift}'' S)$ has nonempty interior in $\mathbb{R}^{d+1}$. -/
theorem interior_convexHull_paraboloidLift_nonempty {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_span : affineSpan ℝ S = ⊤) (hS_not_cosph : ¬ EuclideanGeometry.Cospherical S) :
    (interior (convexHull ℝ (paraboloidLift '' S))).Nonempty := by
  rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top, affineSpan_convexHull]
  exact affineSpan_paraboloidLift_eq_top hS_span hS_not_cosph

/-- Every downward-supported face `Convex.supportFaceSet P u` ($u_{\mathrm{last}} < 0$) of a
full-dimensional polytope `P ⊆ EuclideanSpace ℝ (Fin (d + 1))` is contained in a facet `F` whose
outward unit normal `v` also satisfies `v (Fin.last d) < 0`. -/
theorem exists_lowerFacet_superset_supportFaceSet {P : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hP : Convex.IsPolytope P) (hPint : (interior P).Nonempty)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu_last : u (Fin.last d) < 0) :
    ∃ (F : Set (EuclideanSpace ℝ (Fin (d + 1)))) (v : EuclideanSpace ℝ (Fin (d + 1))),
      Convex.IsFacet P F ∧ ‖v‖ = 1 ∧ v ∈ Convex.normalCone P F ∧ F = Convex.supportFaceSet P v ∧
      v (Fin.last d) < 0 ∧ Convex.supportFaceSet P u ⊆ F := by
  classical
  obtain ⟨p₀, hp₀int⟩ := hPint
  obtain ⟨v, c, hv_prop, hP_eq⟩ := hP.eq_iInter_facet_halfspace ⟨p₀, hp₀int⟩
  let S : Set (EuclideanSpace ℝ (Fin (d + 1))) := Convex.supportFaceSet P u
  have hS_ne : S.Nonempty :=
    Convex.supportFaceSet_nonempty hP.isCompact ⟨p₀, interior_subset hp₀int⟩ u
  have hS_conv : Convex ℝ S := Convex.convex_supportFaceSet hP.convex u
  obtain ⟨x₀, hx₀int⟩ := hS_ne.intrinsicInterior hS_conv
  have hx₀S : x₀ ∈ S := intrinsicInterior_subset hx₀int
  have hx₀P : x₀ ∈ P := Convex.supportFaceSet_subset P u hx₀S
  have hfin : (Set.univ :
      Set {F : Set (EuclideanSpace ℝ (Fin (d + 1))) // Convex.IsFacet P F}).Finite :=
    Set.finite_univ_iff.mpr hP.finite_facets.to_subtype
  let ℱ : Finset {F : Set (EuclideanSpace ℝ (Fin (d + 1))) // Convex.IsFacet P F} := hfin.toFinset
  let ℱ₀ := ℱ.filter fun F ↦ x₀ ∉ F.1
  let gap (F : {F : Set (EuclideanSpace ℝ (Fin (d + 1))) // Convex.IsFacet P F}) : ℝ :=
    (c F - ⟪x₀, v F⟫) / (2 * (|v F (Fin.last d)| + 1))
  have hgap_pos : ∀ F ∈ ℱ₀, 0 < gap F := by
    intro F hF
    have hx₀_not : x₀ ∉ F.1 := (Finset.mem_filter.mp hF).2
    have hx₀_le : ⟪x₀, v F⟫ ≤ c F := by
      have hx₀_in := hP_eq ▸ hx₀P
      exact (Set.mem_iInter.mp hx₀_in F)
    have hx₀_ne : ⟪x₀, v F⟫ ≠ c F := by
      intro heq
      apply hx₀_not
      rw [(hv_prop F).2.2.1, Convex.mem_supportFaceSet_iff]
      refine ⟨hx₀P, fun y hyP ↦ ?_⟩
      have hy_le : ⟪y, v F⟫ ≤ c F := Set.mem_iInter.mp (hP_eq ▸ hyP) F
      linarith
    have hnum : 0 < c F - ⟪x₀, v F⟫ := sub_pos.mpr (lt_of_le_of_ne hx₀_le hx₀_ne)
    have hden : 0 < 2 * (|v F (Fin.last d)| + 1) := by positivity
    exact div_pos hnum hden
  let ε : ℝ := if h : ℱ₀.Nonempty then (ℱ₀.image gap).min' (h.image _) else 1
  have hε_pos : 0 < ε := by
    dsimp [ε]
    split_ifs with h
    · have hmem : (ℱ₀.image gap).min' (h.image _) ∈ ℱ₀.image gap := Finset.min'_mem _ _
      rcases Finset.mem_image.mp hmem with ⟨F, hF, hFeq⟩
      rw [← hFeq]
      exact hgap_pos F hF
    · exact one_pos
  have hε_le : ∀ F ∈ ℱ₀, ε ≤ gap F := by
    intro F hF
    have hne : ℱ₀.Nonempty := ⟨F, hF⟩
    dsimp [ε]
    rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem gap hF)
  let eLast : EuclideanSpace ℝ (Fin (d + 1)) := (0 : EuclideanSpace ℝ (Fin d)).snocCoords 1
  have heLast_inner (w : EuclideanSpace ℝ (Fin (d + 1))) : ⟪eLast, w⟫ = w (Fin.last d) := by
    conv_rhs => rw [← snocCoords_initCoords_last w]
    calc
      ⟪eLast, w⟫ = ⟪(0 : EuclideanSpace ℝ (Fin d)).snocCoords 1,
          w.initCoords.snocCoords (w (Fin.last d))⟫ := by
        rw [snocCoords_initCoords_last]
      _ = ⟪(0 : EuclideanSpace ℝ (Fin d)), w.initCoords⟫ + 1 * w (Fin.last d) :=
        inner_snocCoords _ _ _ _
      _ = (w.initCoords.snocCoords (w (Fin.last d))) (Fin.last d) := by simp
  let z : EuclideanSpace ℝ (Fin (d + 1)) := x₀ - ε • eLast
  have hz_not_P : z ∉ P := by
    intro hzP
    have hle : ⟪z, u⟫ ≤ ⟪x₀, u⟫ := (Convex.mem_supportFaceSet_iff.mp hx₀S).2 z hzP
    have hinner : ⟪z, u⟫ = ⟪x₀, u⟫ - ε * u (Fin.last d) := by
      rw [inner_sub_left, real_inner_smul_left, heLast_inner]
    have hlt : 0 < -(ε * u (Fin.last d)) := neg_pos.mpr (mul_neg_of_pos_of_neg hε_pos hu_last)
    linarith
  have hz_not_inter : z ∉ ⋂ F : {F : Set _ // Convex.IsFacet P F}, {x | ⟪x, v F⟫ ≤ c F} := by
    rwa [← hP_eq]
  rw [Set.mem_iInter] at hz_not_inter
  push Not at hz_not_inter
  obtain ⟨F, hFz⟩ := hz_not_inter
  rw [Set.mem_ofPred_eq, not_le] at hFz
  have hx₀F : x₀ ∈ F.1 := by
    by_contra hx₀_not
    have hF_mem : F ∈ ℱ₀ := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset hfin).mpr (Set.mem_univ F), hx₀_not⟩
    have hεF := hε_le F hF_mem
    have hinner : ⟪z, v F⟫ = ⟪x₀, v F⟫ - ε * v F (Fin.last d) := by
      rw [inner_sub_left, real_inner_smul_left, heLast_inner]
    have hneg_le : -(ε * v F (Fin.last d)) ≤ ε * |v F (Fin.last d)| := by
      calc
        -(ε * v F (Fin.last d)) = ε * (-v F (Fin.last d)) := by ring
        _ ≤ ε * |v F (Fin.last d)| := mul_le_mul_of_nonneg_left (neg_le_abs _) hε_pos.le
    have hmul_le : ε * |v F (Fin.last d)| ≤ 2 * (ε * |v F (Fin.last d)|) := by
      have hnn : 0 ≤ ε * |v F (Fin.last d)| := mul_nonneg hε_pos.le (abs_nonneg _)
      linarith
    have hden_pos : 0 < 2 * (|v F (Fin.last d)| + 1) := by positivity
    have hbound1 : ε * (2 * (|v F (Fin.last d)| + 1)) ≤ c F - ⟪x₀, v F⟫ :=
      (le_div_iff₀ hden_pos).mp hεF
    have hbound2 : 2 * (ε * |v F (Fin.last d)|) < ε * (2 * (|v F (Fin.last d)| + 1)) := by
      have hexp : ε * (2 * (|v F (Fin.last d)| + 1)) = 2 * (ε * |v F (Fin.last d)|) + 2 * ε := by
        ring
      linarith
    linarith
  have hx₀_eq : ⟪x₀, v F⟫ = c F := (hv_prop F).2.2.2 x₀ hx₀F
  have hv_last : v F (Fin.last d) < 0 := by
    have hinner : ⟪z, v F⟫ = ⟪x₀, v F⟫ - ε * v F (Fin.last d) := by
      rw [inner_sub_left, real_inner_smul_left, heLast_inner]
    have hmul_neg : ε * v F (Fin.last d) < 0 := by linarith
    exact ((mul_neg_iff.mp hmul_neg).resolve_right fun ⟨h1, _⟩ ↦ hε_pos.asymm h1).2
  have hSF : S ⊆ F.1 := by
    intro y hyS
    have hyP : y ∈ P := Convex.supportFaceSet_subset P u hyS
    let g : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] ℝ :=
      { toFun := fun q ↦ c F - ⟪q, v F⟫
        linear := -(innerSL ℝ (v F)).toLinearMap
        map_vadd' := fun p q ↦ by
          simp only [vadd_eq_add, LinearMap.neg_apply, ContinuousLinearMap.coe_coe,
            innerSL_apply_apply, inner_add_right, real_inner_comm (v F)]
          ring }
    have hg_nonneg : ∀ q ∈ S, 0 ≤ g q := fun q hqS ↦ by
      have hqP : q ∈ P := Convex.supportFaceSet_subset P u hqS
      have hle : ⟪q, v F⟫ ≤ c F := Set.mem_iInter.mp (hP_eq ▸ hqP) F
      change 0 ≤ c F - ⟪q, v F⟫
      linarith
    have hg_x₀ : g x₀ = 0 := by
      change c F - ⟪x₀, v F⟫ = 0
      linarith
    have hg_y : g y = 0 :=
      TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nonneg hx₀int hg_x₀ hyS
    have hy_eq : ⟪y, v F⟫ = c F := by
      change c F - ⟪y, v F⟫ = 0 at hg_y
      linarith
    rw [(hv_prop F).2.2.1, Convex.mem_supportFaceSet_iff]
    refine ⟨hyP, fun w hwP ↦ ?_⟩
    have hw_le : ⟪w, v F⟫ ≤ c F := Set.mem_iInter.mp (hP_eq ▸ hwP) F
    linarith
  exact ⟨F.1, v F, F.2, (hv_prop F).1, (hv_prop F).2.1, (hv_prop F).2.2.1, hv_last, hSF⟩

/-- For any set `F` contained in a non-vertical supporting hyperplane
`{z ∈ P | ⟪z, v⟫ = α}` (for instance `F = Convex.supportFaceSet P v` with `v (Fin.last d) ≠ 0`),
its preimage under `EuclideanSpace.paraboloidLift` is cospherical in $\mathbb{R}^d$. -/
theorem cospherical_preimage_paraboloidLift_of_lowerFacet
    {P F : Set (EuclideanSpace ℝ (Fin (d + 1)))} {v : EuclideanSpace ℝ (Fin (d + 1))}
    (hv_last : v (Fin.last d) ≠ 0) (hF_eq : F = Convex.supportFaceSet P v) :
    EuclideanGeometry.Cospherical {x : EuclideanSpace ℝ (Fin d) | paraboloidLift x ∈ F} := by
  rcases ({x : EuclideanSpace ℝ (Fin d) | paraboloidLift x ∈ F}).eq_empty_or_nonempty
    with hemp | ⟨x₀, hx₀⟩
  · rw [hemp]
    rw [EuclideanGeometry.cospherical_def]
    exact ⟨0, 0, fun _ h ↦ False.elim h⟩
  · have hx₀' : paraboloidLift x₀ ∈ Convex.supportFaceSet P v := hF_eq ▸ hx₀
    refine cospherical_of_forall_inner_paraboloidLift_eq (α := ⟪paraboloidLift x₀, v⟫) hv_last ?_
    intro x hx
    have hx' : paraboloidLift x ∈ Convex.supportFaceSet P v := hF_eq ▸ hx
    exact le_antisymm ((Convex.mem_supportFaceSet_iff.mp hx₀').2 _ hx'.1)
      ((Convex.mem_supportFaceSet_iff.mp hx').2 _ hx₀'.1)

end AffineSpanAndLowerFacets

section Witnesses

/-- Positive witness in $\mathbb{R}^1$: the lifted non-cospherical triple `{-e₀, 0, e₀}` affinely
spans $\mathbb{R}^2$. -/
theorem affineSpan_paraboloidLift_fin_one_witness :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    affineSpan ℝ (paraboloidLift '' ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin 1)))) = ⊤ := by
  intro e₀
  have hne : ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin 1))).Nonempty := ⟨0, by simp⟩
  have hspan : affineSpan ℝ ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne, eq_top_iff]
    intro v _
    have hv : v = (v 0) • e₀ := by
      ext i
      fin_cases i
      simp [e₀]
    rw [hv]
    have he₀_in : e₀ ∈ ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
    have h0_in : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ({-e₀, 0, e₀} : Set _) :=
      Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    exact (vectorSpan ℝ _).smul_mem (v 0)
      (by simpa using vsub_mem_vectorSpan ℝ he₀_in h0_in)
  have hnot_cosph : ¬ EuclideanGeometry.Cospherical
      ({-e₀, 0, e₀} : Set (EuclideanSpace ℝ (Fin 1))) := by
    rw [EuclideanGeometry.cospherical_def]
    rintro ⟨c, r, hc⟩
    have hm := hc (-e₀) (Set.mem_insert _ _)
    have hz := hc 0 (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    have hp := hc e₀ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
    have hdist (x : EuclideanSpace ℝ (Fin 1)) : dist x c ^ 2 = (x 0 - c 0) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_one, Real.dist_eq, sq_abs]
    have h1 : (-1 - c 0) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hm
      rwa [hdist, PiLp.neg_apply, show e₀ 0 = 1 from by simp [e₀]] at this
    have h2 : (0 - c 0) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hz
      rwa [hdist, PiLp.zero_apply] at this
    have h3 : (1 - c 0) ^ 2 = r ^ 2 := by
      have := congrArg (· ^ 2) hp
      rwa [hdist, show e₀ 0 = 1 from by simp [e₀]] at this
    linarith
  exact affineSpan_paraboloidLift_eq_top hspan hnot_cosph

/-- Negative witness in $\mathbb{R}^1$: the lifted pair `{-e₀, e₀}` lies on a sphere and spans
only a proper affine subspace of $\mathbb{R}^2$. -/
theorem affineSpan_paraboloidLift_fin_one_cospherical_ne_top :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    affineSpan ℝ (paraboloidLift '' ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1)))) ≠ ⊤ := by
  intro e₀ htop
  have hlast (p : EuclideanSpace ℝ (Fin 2)) :
      p ∈ affineSpan ℝ (paraboloidLift '' ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1)))) →
        p (Fin.last 1) = 1 := by
    intro hp
    let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
      { carrier := {q | q (Fin.last 1) = 1}
        smul_vsub_vadd_mem' := fun c q₁ q₂ q₃ h₁ h₂ h₃ ↦ by
          change (c • (q₁ - q₂) + q₃) (Fin.last 1) = 1
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          change q₁ (Fin.last 1) = 1 at h₁
          change q₂ (Fin.last 1) = 1 at h₂
          change q₃ (Fin.last 1) = 1 at h₃
          rw [h₁, h₂, h₃]
          ring }
    have hsub : paraboloidLift '' ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1))) ⊆ (H : Set _) := by
      rintro _ ⟨x, (rfl | rfl), rfl⟩
      · change paraboloidLift (-e₀) (Fin.last 1) = 1
        rw [paraboloidLift_last, norm_neg, show ‖e₀‖ = 1 by simp [e₀], one_pow]
      · change paraboloidLift e₀ (Fin.last 1) = 1
        rw [paraboloidLift_last, show ‖e₀‖ = 1 by simp [e₀], one_pow]
    have hle : affineSpan ℝ (paraboloidLift '' ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 1)))) ≤ H :=
      affineSpan_le.mpr hsub
    exact hle hp
  have h0 := hlast 0 (htop ▸ AffineSubspace.mem_top ℝ _ 0)
  simp at h0

end Witnesses

end EuclideanSpace
