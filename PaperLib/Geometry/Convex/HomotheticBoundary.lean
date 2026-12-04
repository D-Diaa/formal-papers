module

public import PaperLib.Analysis.NormedSpace.RotundPoint
public import PaperLib.Geometry.Convex.HomotheticBoundary.Basic
public import PaperLib.Geometry.Convex.HomotheticBoundary.Scale

/-!
# Homothetic Planar Convex Boundaries and Two-Point Sphere Intersections

This module re-exports the convex-body boundary toolkit and Schäffer's theorem on intersections of
homothetic planar convex boundaries (`PaperLib.Geometry.Convex.HomotheticBoundary.Basic`,
`PaperLib.Geometry.Convex.HomotheticBoundary.Scale`) and establishes the Two-Point Sphere
Intersection Theorem in arbitrary two-dimensional real normed spaces.

## Main declarations

- **Radius positivity and non-segment-endpoint equivalences**:
  - `Convex.pos_of_ne_of_mem_sphere`: two distinct points on a metric sphere force a positive
    radius.
  - `Convex.forall_not_mem_proper_segment_sphere_iff_not_segment_endpoint`: a point $a \in S(p, r)$
    lies on no proper closed line segment in $S(p, r)$ if and only if $a - p$ is not an endpoint of
    any proper closed line segment in $S(0, r)$.
  - `Convex.not_segment_endpoint_sphere_iff_forall_midpoint_eq`: equivalence with Arthan's
    sphere-midpoint condition at $a - p$.
  - `Convex.not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay`: equivalence with the
    same-direction triangle-equality characterization `NormedSpace.IsSameDirection u (a - p) ↔
    SameRay ℝ u (a - p)` from `PaperLib.Analysis.NormedSpace.RotundPoint`.
- **Two-Point Sphere Intersection Theorem (`\label{thm:convex-two-point-sphere}`)**:
  - `Convex.sphere_inter_eq_pair_of_not_segment_endpoint`: in any two-dimensional real normed
    space, if two spheres with distinct center–radius pairs meet at distinct points $a \ne b$ such
    that each of $a$ and $b$ is not a segment endpoint on at least one of the two spheres (with no
    extra radius-positivity assumptions), then $S(p, r) \cap S(q, s) = \{a, b\}$.
  - `Convex.sphere_inter_eq_pair_of_forall_isSameDirection_sameRay`: same conclusion phrased via
    `NormedSpace.IsSameDirection` and `SameRay`.
  - `Convex.sphere_inter_eq_pair_of_forall_midpoint_eq`: same conclusion phrased via the midpoint
    criterion.
  - `Convex.sphere_inter_eq_pair_of_strictConvexSpace`: specialization to strictly convex
    two-dimensional real normed spaces.
  - `Convex.exists_subset_pair_sphere_inter_of_strictConvexSpace`,
    `Convex.finite_and_ncard_sphere_inter_le_two_of_strictConvexSpace`: any two spheres with
    distinct center–radius pairs in a strictly convex two-dimensional real normed space intersect
    in at most two points.
- **Sharpness witness**:
  - `Convex.exists_three_points_sphere_inter_withLpTop`: in `WithLp ⊤ (ℝ × ℝ)`, two distinct
    spheres meet in at least three points (hence $S(p, r) \cap S(q, s) \ne \{a, b\}$) even when
    $a - p$, $a - q$, and $b - q$ are all extreme points (`NormedSpace.IsRotundPoint`) of their
    closed balls, showing that the non-segment-endpoint hypothesis is sharp and strictly stronger
    than extreme-point rotundity.
-/

@[expose] public section

open Metric Set

namespace Convex

/-! ### 1. Sphere radius positivity and non-segment-endpoint equivalences -/

section NonSegmentEndpoint

/-- In any metric space, if a sphere $S(p, r)$ contains two distinct points $a \ne b$, then its
radius $r$ is strictly positive. -/
theorem pos_of_ne_of_mem_sphere {X : Type*} [MetricSpace X] {p a b : X} {r : ℝ}
    (hab : a ≠ b) (ha : a ∈ sphere p r) (hb : b ∈ sphere p r) : 0 < r := by
  have hpos : 0 < dist a b := dist_pos.mpr hab
  have htri : dist a b ≤ dist a p + dist p b := dist_triangle a p b
  rw [dist_comm p b, mem_sphere.mp ha, mem_sphere.mp hb] at htri
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma segment_translate_subset_sphere_zero {p x y : E} {r : ℝ}
    (hseg : segment ℝ x y ⊆ sphere p r) :
    segment ℝ (x - p) (y - p) ⊆ sphere (0 : E) r := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have hmem : s • x + t • y ∈ sphere p r := hseg ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_sphere_zero_iff_norm]
  rw [mem_sphere, dist_eq_norm] at hmem
  have hlin : s • (x - p) + t • (y - p) = (s • x + t • y) - p := by
    calc s • (x - p) + t • (y - p) = (s • x + t • y) - (s + t) • p := by module
      _ = (s • x + t • y) - p := by rw [hst, one_smul]
  rwa [hlin]

private lemma segment_add_subset_sphere {p u v : E} {r : ℝ}
    (hseg : segment ℝ u v ⊆ sphere (0 : E) r) :
    segment ℝ (u + p) (v + p) ⊆ sphere p r := by
  rintro _ ⟨s, t, hs, ht, hst, rfl⟩
  have hmem : s • u + t • v ∈ sphere (0 : E) r := hseg ⟨s, t, hs, ht, hst, rfl⟩
  rw [mem_sphere, dist_eq_norm]
  rw [mem_sphere_zero_iff_norm] at hmem
  have hlin : s • (u + p) + t • (v + p) - p = s • u + t • v := by
    calc s • (u + p) + t • (v + p) - p = s • u + t • v + (s + t) • p - p := by module
      _ = s • u + t • v := by rw [hst, one_smul, add_sub_cancel_right]
  rwa [hlin]

/-- A point $a \in S(p, r)$ in a real normed space belongs to no proper closed line segment
contained in $S(p, r)$ if and only if $a - p$ is not an endpoint of any proper closed line segment
contained in $S(0, r)$. -/
theorem forall_not_mem_proper_segment_sphere_iff_not_segment_endpoint {p a : E} {r : ℝ} :
    (∀ x y : E, x ≠ y → segment ℝ x y ⊆ sphere p r → a ∉ segment ℝ x y) ↔
      ∀ x ∈ sphere (0 : E) r, segment ℝ (a - p) x ⊆ sphere (0 : E) r → x = a - p := by
  constructor
  · intro h x _ hseg
    by_contra hne
    have hseg' : segment ℝ a (x + p) ⊆ sphere p r := by
      simpa only [sub_add_cancel] using segment_add_subset_sphere (p := p) hseg
    have hne' : a ≠ x + p := fun heq ↦ hne (by rw [heq, add_sub_cancel_right])
    exact h a (x + p) hne' hseg' (left_mem_segment ℝ a (x + p))
  · intro h x y hxy hseg ha_mem
    have hx_sub : segment ℝ a x ⊆ sphere p r :=
      ((convex_segment x y).segment_subset ha_mem (left_mem_segment ℝ x y)).trans hseg
    have hy_sub : segment ℝ a y ⊆ sphere p r :=
      ((convex_segment x y).segment_subset ha_mem (right_mem_segment ℝ x y)).trans hseg
    have hx_eq : x - p = a - p :=
      h (x - p) (segment_translate_subset_sphere_zero hx_sub (right_mem_segment ℝ _ _))
        (segment_translate_subset_sphere_zero hx_sub)
    have hy_eq : y - p = a - p :=
      h (y - p) (segment_translate_subset_sphere_zero hy_sub (right_mem_segment ℝ _ _))
        (segment_translate_subset_sphere_zero hy_sub)
    exact hxy (sub_left_inj.mp (hx_eq.trans hy_eq.symm))

/-- For a point $a \in S(p, r)$ in a real normed space, $a - p$ is not an endpoint of any proper
closed line segment in $S(0, r)$ if and only if every vector $x$ with $\|x\| = r$ and
$\|\tfrac{1}{2}(x + (a - p))\| = r$ equals $a - p$. -/
theorem not_segment_endpoint_sphere_iff_forall_midpoint_eq {p a : E} {r : ℝ}
    (ha : a ∈ sphere p r) :
    (∀ x ∈ sphere (0 : E) r, segment ℝ (a - p) x ⊆ sphere (0 : E) r → x = a - p) ↔
      ∀ x : E, ‖x‖ = r → ‖(1 / 2 : ℝ) • (x + (a - p))‖ = r → x = a - p := by
  have hap : ‖a - p‖ = r := by simpa [mem_sphere, dist_eq_norm] using ha
  constructor
  · intro h x hx hmid
    have hseg : segment ℝ (a - p) x ⊆ sphere (0 : E) r := by
      rw [segment_symm, NormedSpace.segment_subset_sphere_zero_iff_midpoint]
      exact ⟨hx, hap, hmid⟩
    exact h x (mem_sphere_zero_iff_norm.mpr hx) hseg
  · intro h x _ hseg
    rw [segment_symm, NormedSpace.segment_subset_sphere_zero_iff_midpoint] at hseg
    exact h x hseg.1 hseg.2.2

/-- For a point $a \in S(p, r)$ in a real normed space, $a - p$ is not an endpoint of any proper
closed line segment in $S(0, r)$ if and only if triangle equality with $a - p$ coincides with
`SameRay ℝ`. -/
theorem not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay {p a : E} {r : ℝ}
    (ha : a ∈ sphere p r) :
    (∀ x ∈ sphere (0 : E) r, segment ℝ (a - p) x ⊆ sphere (0 : E) r → x = a - p) ↔
      ∀ u : E, NormedSpace.IsSameDirection u (a - p) ↔ SameRay ℝ u (a - p) := by
  have hap : ‖a - p‖ = r := by simpa [mem_sphere, dist_eq_norm] using ha
  rw [← NormedSpace.forall_segment_subset_sphere_eq_iff_forall_isSameDirection_sameRay (a - p),
    hap]
  constructor
  · intro h u hseg
    rw [segment_symm] at hseg
    exact h u (hseg (right_mem_segment ℝ (a - p) u)) hseg
  · intro h u _ hseg
    exact h u (by rwa [segment_symm])

end NonSegmentEndpoint

/-! ### 2. Two-Point Sphere Intersection Theorem in 2D real normed spaces -/

section TwoPointSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Two-Point Sphere Intersection Theorem**: in any two-dimensional real normed space $V$, let
$S(p, r)$ and $S(q, s)$ be spheres with $(p, r) \ne (q, s)$ meeting at two distinct points
$a \ne b$. If for $a$ at least one of $a - p \in S(0, r)$ or $a - q \in S(0, s)$ is not an
endpoint of any proper closed line segment in its sphere, and likewise for $b$, then
$S(p, r) \cap S(q, s) = \{a, b\}$. -/
theorem sphere_inter_eq_pair_of_not_segment_endpoint (hdim : Module.finrank ℝ V = 2)
    {p q a b : V} {r s : ℝ} (hne : (p, r) ≠ (q, s)) (hab : a ≠ b)
    (ha : a ∈ sphere p r ∩ sphere q s) (hb : b ∈ sphere p r ∩ sphere q s)
    (ha_rot :
      (∀ x ∈ sphere (0 : V) r, segment ℝ (a - p) x ⊆ sphere (0 : V) r → x = a - p) ∨
      (∀ x ∈ sphere (0 : V) s, segment ℝ (a - q) x ⊆ sphere (0 : V) s → x = a - q))
    (hb_rot :
      (∀ x ∈ sphere (0 : V) r, segment ℝ (b - p) x ⊆ sphere (0 : V) r → x = b - p) ∨
      (∀ x ∈ sphere (0 : V) s, segment ℝ (b - q) x ⊆ sphere (0 : V) s → x = b - q)) :
    sphere p r ∩ sphere q s = {a, b} := by
  have hr : 0 < r := pos_of_ne_of_mem_sphere hab ha.1 hb.1
  have hs : 0 < s := pos_of_ne_of_mem_sphere hab ha.2 hb.2
  have hnot {z : V}
      (hz : (∀ x ∈ sphere (0 : V) r, segment ℝ (z - p) x ⊆ sphere (0 : V) r → x = z - p) ∨
        (∀ x ∈ sphere (0 : V) s, segment ℝ (z - q) x ⊆ sphere (0 : V) s → x = z - q)) :
      ∀ x y : V, x ≠ y → segment ℝ x y ⊆ sphere p r ∩ sphere q s → z ∉ segment ℝ x y := by
    intro x y hxy hsub
    rcases hz with hzp | hzq
    · exact (forall_not_mem_proper_segment_sphere_iff_not_segment_endpoint.mpr hzp)
        x y hxy (hsub.trans inter_subset_left)
    · exact (forall_not_mem_proper_segment_sphere_iff_not_segment_endpoint.mpr hzq)
        x y hxy (hsub.trans inter_subset_right)
  exact sphere_inter_eq_pair_of_not_mem_proper_segment hdim hr hs hne hab ha hb
    (hnot ha_rot) (hnot hb_rot)

/-- **Two-Point Sphere Intersection Theorem** phrased via `NormedSpace.IsSameDirection` and
`SameRay`: in any two-dimensional real normed space, if two spheres with $(p, r) \ne (q, s)$ meet
at distinct points $a \ne b$ and triangle equality coincides with `SameRay` for at least one
radius vector at $a$ and at least one at $b$, then $S(p, r) \cap S(q, s) = \{a, b\}$. -/
theorem sphere_inter_eq_pair_of_forall_isSameDirection_sameRay (hdim : Module.finrank ℝ V = 2)
    {p q a b : V} {r s : ℝ} (hne : (p, r) ≠ (q, s)) (hab : a ≠ b)
    (ha : a ∈ sphere p r ∩ sphere q s) (hb : b ∈ sphere p r ∩ sphere q s)
    (ha_sd :
      (∀ u : V, NormedSpace.IsSameDirection u (a - p) ↔ SameRay ℝ u (a - p)) ∨
      (∀ u : V, NormedSpace.IsSameDirection u (a - q) ↔ SameRay ℝ u (a - q)))
    (hb_sd :
      (∀ u : V, NormedSpace.IsSameDirection u (b - p) ↔ SameRay ℝ u (b - p)) ∨
      (∀ u : V, NormedSpace.IsSameDirection u (b - q) ↔ SameRay ℝ u (b - q))) :
    sphere p r ∩ sphere q s = {a, b} :=
  sphere_inter_eq_pair_of_not_segment_endpoint hdim hne hab ha hb
    (ha_sd.imp (not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay ha.1).mpr
      (not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay ha.2).mpr)
    (hb_sd.imp (not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay hb.1).mpr
      (not_segment_endpoint_sphere_iff_forall_isSameDirection_sameRay hb.2).mpr)

/-- **Two-Point Sphere Intersection Theorem** phrased via Arthan's sphere-midpoint criterion. -/
theorem sphere_inter_eq_pair_of_forall_midpoint_eq (hdim : Module.finrank ℝ V = 2)
    {p q a b : V} {r s : ℝ} (hne : (p, r) ≠ (q, s)) (hab : a ≠ b)
    (ha : a ∈ sphere p r ∩ sphere q s) (hb : b ∈ sphere p r ∩ sphere q s)
    (ha_mid :
      (∀ x : V, ‖x‖ = r → ‖(1 / 2 : ℝ) • (x + (a - p))‖ = r → x = a - p) ∨
      (∀ x : V, ‖x‖ = s → ‖(1 / 2 : ℝ) • (x + (a - q))‖ = s → x = a - q))
    (hb_mid :
      (∀ x : V, ‖x‖ = r → ‖(1 / 2 : ℝ) • (x + (b - p))‖ = r → x = b - p) ∨
      (∀ x : V, ‖x‖ = s → ‖(1 / 2 : ℝ) • (x + (b - q))‖ = s → x = b - q)) :
    sphere p r ∩ sphere q s = {a, b} :=
  sphere_inter_eq_pair_of_not_segment_endpoint hdim hne hab ha hb
    (ha_mid.imp (not_segment_endpoint_sphere_iff_forall_midpoint_eq ha.1).mpr
      (not_segment_endpoint_sphere_iff_forall_midpoint_eq ha.2).mpr)
    (hb_mid.imp (not_segment_endpoint_sphere_iff_forall_midpoint_eq hb.1).mpr
      (not_segment_endpoint_sphere_iff_forall_midpoint_eq hb.2).mpr)

/-- In any strictly convex two-dimensional real normed space, if two spheres with distinct
center–radius pairs $(p, r) \ne (q, s)$ contain two distinct points $a \ne b$, then their
intersection is precisely $\{a, b\}$. -/
theorem sphere_inter_eq_pair_of_strictConvexSpace [StrictConvexSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {p q a b : V} {r s : ℝ}
    (hne : (p, r) ≠ (q, s)) (hab : a ≠ b)
    (ha : a ∈ sphere p r ∩ sphere q s) (hb : b ∈ sphere p r ∩ sphere q s) :
    sphere p r ∩ sphere q s = {a, b} :=
  sphere_inter_eq_pair_of_forall_isSameDirection_sameRay hdim hne hab ha hb
    (Or.inl fun _ ↦ NormedSpace.isSameDirection_iff_sameRay_of_strictConvexSpace)
    (Or.inl fun _ ↦ NormedSpace.isSameDirection_iff_sameRay_of_strictConvexSpace)

/-- In any strictly convex two-dimensional real normed space, any two spheres with distinct
center–radius pairs $(p, r) \ne (q, s)$ meet in a subset of a two-element set $\{a, b\}$. -/
theorem exists_subset_pair_sphere_inter_of_strictConvexSpace [StrictConvexSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {p q : V} {r s : ℝ} (hne : (p, r) ≠ (q, s)) :
    ∃ a b : V, sphere p r ∩ sphere q s ⊆ {a, b} := by
  by_cases hsub : (sphere p r ∩ sphere q s).Subsingleton
  · rcases (sphere p r ∩ sphere q s).eq_empty_or_nonempty with hemp | ⟨a, ha⟩
    · exact ⟨p, p, by rw [hemp]; exact empty_subset _⟩
    · exact ⟨a, a, fun x hx ↦ by rw [hsub hx ha]; exact mem_insert a _⟩
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨a, ha, b, hb, hab⟩ := hsub
    exact ⟨a, b, (sphere_inter_eq_pair_of_strictConvexSpace hdim hne hab ha hb).subset⟩

/-- In any strictly convex two-dimensional real normed space, any two spheres with distinct
center–radius pairs $(p, r) \ne (q, s)$ intersect in a finite set of cardinality at most $2$. -/
theorem finite_and_ncard_sphere_inter_le_two_of_strictConvexSpace [StrictConvexSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {p q : V} {r s : ℝ} (hne : (p, r) ≠ (q, s)) :
    (sphere p r ∩ sphere q s).Finite ∧ (sphere p r ∩ sphere q s).ncard ≤ 2 := by
  obtain ⟨a, b, hsub⟩ := exists_subset_pair_sphere_inter_of_strictConvexSpace hdim hne
  have hfin : ({a, b} : Set V).Finite := (finite_singleton b).insert a
  refine ⟨hfin.subset hsub, (ncard_le_ncard hsub hfin).trans ?_⟩
  exact (ncard_insert_le a {b}).trans (by simp)

end TwoPointSphere

/-! ### 3. Sharpness witness in `WithLp ⊤ (ℝ × ℝ)` -/

section SharpnessWitness

private lemma isRotundPoint_withLpTop_of_abs_eq {α β : ℝ} (hα : α ≠ 0) (hab : |α| = |β|) :
    NormedSpace.IsRotundPoint (WithLp.toLp ⊤ (α, β)) := by
  rw [NormedSpace.isRotundPoint_iff_forall_midpoint_eq]
  have hnorm : ‖WithLp.toLp ⊤ (α, β)‖ = |α| := by
    rw [WithLp.prod_norm_eq_sup]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, ← hab, max_self]
  refine ⟨fun h0 ↦ hα (congrArg WithLp.fst h0), fun y z hy hz hmid ↦ ?_⟩
  rw [hnorm] at hy hz
  rw [WithLp.prod_norm_eq_sup, max_le_iff] at hy hz
  have h1 : 2 * α = y.fst + z.fst := by
    simpa only [WithLp.smul_fst, WithLp.add_fst, WithLp.toLp_fst, smul_eq_mul] using
      congrArg WithLp.fst hmid
  have h2 : 2 * β = y.snd + z.snd := by
    simpa only [WithLp.smul_snd, WithLp.add_snd, WithLp.toLp_snd, smul_eq_mul] using
      congrArg WithLp.snd hmid
  have hy1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hy.1)
  have hz1 := abs_le.mp (by simpa only [Real.norm_eq_abs] using hz.1)
  have hy2 := abs_le.mp (by simpa only [Real.norm_eq_abs, hab] using hy.2)
  have hz2 := abs_le.mp (by simpa only [Real.norm_eq_abs, hab] using hz.2)
  have hfst : y.fst = z.fst := by
    rcases le_or_gt 0 α with h | h
    · rw [abs_of_nonneg h] at hy1 hz1; linarith
    · rw [abs_of_neg h] at hy1 hz1; linarith
  have hsnd : y.snd = z.snd := by
    rcases le_or_gt 0 β with h | h
    · rw [abs_of_nonneg h] at hy2 hz2; linarith
    · rw [abs_of_neg h] at hy2 hz2; linarith
  exact WithLp.ofLp_injective ⊤ (Prod.ext hfst hsnd)

/-- Sharpness witness for the Two-Point Sphere Intersection Theorem in the two-dimensional
$L^\infty$ plane `WithLp ⊤ (ℝ × ℝ)`: the distinct spheres $S((0, 0), 1)$ and $S((1/2, 1/2), 1/2)$
meet in the three distinct points $a = (1, 1)$, $b = (0, 1)$, and $c = (1, 0)$ (so their
intersection is not $\{a, b\}$), even though $a - p$, $a - q$, and $b - q$ are all extreme points
(`NormedSpace.IsRotundPoint`) of their respective closed balls. Thus the non-segment-endpoint
condition cannot be dropped or weakened to extreme-point rotundity. -/
theorem exists_three_points_sphere_inter_withLpTop :
    ∃ (p q a b c : WithLp ⊤ (ℝ × ℝ)) (r s : ℝ),
      p ≠ q ∧ (p, r) ≠ (q, s) ∧ a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      a ∈ sphere p r ∩ sphere q s ∧
      b ∈ sphere p r ∩ sphere q s ∧
      c ∈ sphere p r ∩ sphere q s ∧
      sphere p r ∩ sphere q s ≠ {a, b} ∧
      NormedSpace.IsRotundPoint (a - p) ∧
      NormedSpace.IsRotundPoint (a - q) ∧
      NormedSpace.IsRotundPoint (b - q) := by
  let p : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((0 : ℝ), (0 : ℝ))
  let q : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((1 / 2 : ℝ), (1 / 2 : ℝ))
  let a : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ))
  let b : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((0 : ℝ), (1 : ℝ))
  let c : WithLp ⊤ (ℝ × ℝ) := WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ))
  have hnorm (x y : ℝ) : ‖WithLp.toLp ⊤ (x, y)‖ = max |x| |y| := by
    rw [WithLp.prod_norm_eq_sup]; simp [Real.norm_eq_abs]
  have hsub (x₁ y₁ x₂ y₂ : ℝ) :
      WithLp.toLp ⊤ (x₁, y₁) - WithLp.toLp ⊤ (x₂, y₂) = WithLp.toLp ⊤ (x₁ - x₂, y₁ - y₂) :=
    WithLp.ofLp_injective ⊤ rfl
  have hap_eq : a - p = WithLp.toLp ⊤ ((1 : ℝ), (1 : ℝ)) := by
    dsimp [a, p]; rw [hsub]; congr 1; norm_num
  have haq_eq : a - q = WithLp.toLp ⊤ ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    dsimp [a, q]; rw [hsub]; congr 1; norm_num
  have hbp_eq : b - p = WithLp.toLp ⊤ ((0 : ℝ), (1 : ℝ)) := by
    dsimp [b, p]; rw [hsub]; congr 1; norm_num
  have hbq_eq : b - q = WithLp.toLp ⊤ ((-1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    dsimp [b, q]; rw [hsub]; congr 1; norm_num
  have hcp_eq : c - p = WithLp.toLp ⊤ ((1 : ℝ), (0 : ℝ)) := by
    dsimp [c, p]; rw [hsub]; congr 1; norm_num
  have hcq_eq : c - q = WithLp.toLp ⊤ ((1 / 2 : ℝ), (-1 / 2 : ℝ)) := by
    dsimp [c, q]; rw [hsub]; congr 1; norm_num
  have hpq : p ≠ q := fun h ↦ by
    have := congrArg WithLp.fst h; simp only [p, q, WithLp.toLp_fst] at this; norm_num at this
  have hab : a ≠ b := fun h ↦ by
    have := congrArg WithLp.fst h; simp only [a, b, WithLp.toLp_fst] at this; norm_num at this
  have hca : c ≠ a := fun h ↦ by
    have := congrArg WithLp.snd h; simp only [c, a, WithLp.toLp_snd] at this; norm_num at this
  have hcb : c ≠ b := fun h ↦ by
    have := congrArg WithLp.fst h; simp only [c, b, WithLp.toLp_fst] at this; norm_num at this
  have ha_mem : a ∈ sphere p 1 ∩ sphere q (1 / 2) := by
    simp only [mem_inter_iff, mem_sphere, dist_eq_norm, hap_eq, haq_eq, hnorm]; norm_num
  have hb_mem : b ∈ sphere p 1 ∩ sphere q (1 / 2) := by
    simp only [mem_inter_iff, mem_sphere, dist_eq_norm, hbp_eq, hbq_eq, hnorm]; norm_num
  have hc_mem : c ∈ sphere p 1 ∩ sphere q (1 / 2) := by
    simp only [mem_inter_iff, mem_sphere, dist_eq_norm, hcp_eq, hcq_eq, hnorm]; norm_num
  refine ⟨p, q, a, b, c, 1, 1 / 2, hpq, fun h ↦ hpq (congrArg Prod.fst h), hab, hca, hcb,
    ha_mem, hb_mem, hc_mem, fun heq ↦ ?_, ?_, ?_, ?_⟩
  · have hc_pair : c ∈ ({a, b} : Set (WithLp ⊤ (ℝ × ℝ))) := heq ▸ hc_mem
    rcases hc_pair with h | h
    · exact hca h
    · exact hcb h
  · rw [hap_eq]; exact isRotundPoint_withLpTop_of_abs_eq (by norm_num) (by norm_num)
  · rw [haq_eq]; exact isRotundPoint_withLpTop_of_abs_eq (by norm_num) (by norm_num)
  · rw [hbq_eq]; exact isRotundPoint_withLpTop_of_abs_eq (by norm_num) (by norm_num)

end SharpnessWitness

end Convex
