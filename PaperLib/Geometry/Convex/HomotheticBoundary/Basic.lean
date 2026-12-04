module

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Convex-Body Boundary Geometry and Translated Planar Homotheties

General convex-body boundary geometry in real normed and inner product spaces together with the
collinearity, disjoint-interior, and unit-scale translation cases of Schäffer's theorem on
intersections of homothetic planar convex boundaries (after J. J. Schäffer 1967 and
R. D. Arthan 2010):

- **Point-or-proper-segment predicate**: `Convex.IsPointOrProperSegment` with `_def`/`_iff` API,
  convexity, compactness, connectedness, affine-equivalence invariance, and witnesses.
- **General convex-body boundary toolkit**: interior-segment lemma along lines
  (`Convex.line_mem_interior_of_between`), unique positive ray exit on `frontier K` from an
  interior point, line-intersection closed-segment and boundary-endpoint characterization,
  collinear compact convex classification, boundary distinctness of distinct positive homotheties
  (`Convex.frontier_ne_frontier_homothety_of_ne`), and the closed convex-hull unit-sphere boundary
  identity `frontier (convexHull ℝ C) ∩ sphere 0 1 = C`.
- **Planar collinearity, disjoint interiors, and unit-scale translations**: empty-interior convex
  sets in 2D are collinear; disjoint-interior homotheties meet in empty, a point, or a proper
  segment; and for a nontrivial translate `v +ᵥ K` (`v ≠ 0`) of a compact convex set `K` in 2D,
  `frontier K ∩ frontier (v +ᵥ K)` is the union of two disjoint sets each empty, a singleton, or a
  proper closed line segment.

## Main declarations

- `Convex.IsPointOrProperSegment`, `Convex.isPointOrProperSegment_def`,
  `Convex.isPointOrProperSegment_iff`, `Convex.isPointOrProperSegment_iff_exists_segment`,
  `Convex.exists_isPointOrProperSegment`, `Convex.exists_not_isPointOrProperSegment`.
- `Convex.line_mem_interior_of_between`, `Convex.ray_frontier_spec_of_mem_interior`,
  `Convex.existsUnique_ray_frontier_of_mem_interior`,
  `Convex.line_inter_eq_segment_of_mem_interior`,
  `Convex.compact_convex_subset_line_eq_empty_or_isPointOrProperSegment`,
  `Convex.compact_convex_collinear_eq_empty_or_isPointOrProperSegment`,
  `Convex.frontier_ne_frontier_homothety_of_ne`.
- `Convex.closure_convexHull_inter_sphere_eq`, `Convex.frontier_convexHull_inter_sphere_eq`,
  `Convex.frontier_convexHull_inter_frontier_closedBall_eq`.
- `Convex.linearEquivOfDetNeZero`, `Convex.homeomorphOfLinearEquivProd`,
  `Convex.positiveHomothetyHomeomorph`, `Convex.collinear_of_convex_of_interior_eq_empty_prod`,
  `Convex.collinear_of_convex_of_interior_eq_empty`, `Convex.closure_interior_inter_eq`,
  `Convex.frontier_inter_eq_empty_or_seg_of_interior_inter_eq_empty`.
- `Convex.frontier_inter_translate_prod_eq_union_two_disjoint`,
  `Convex.frontier_inter_vadd_eq_union_two_disjoint`.
-/

@[expose] public section

open Metric Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

/-! ### 1. Point-or-proper-segment predicate -/

section PointOrProperSegment

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset $K$ of a real vector space $E$ is a singleton or a proper closed line segment if
either $K = \{p\}$ for some $p \in E$, or $K = [a, b]$ for distinct endpoints $a \ne b$. -/
def IsPointOrProperSegment (K : Set E) : Prop :=
  (∃ p : E, K = {p}) ∨ ∃ a b : E, a ≠ b ∧ K = segment ℝ a b

lemma isPointOrProperSegment_def (K : Set E) :
    IsPointOrProperSegment K = ((∃ p : E, K = {p}) ∨ ∃ a b : E, a ≠ b ∧ K = segment ℝ a b) :=
  rfl

@[simp, grind =]
lemma isPointOrProperSegment_iff {K : Set E} :
    IsPointOrProperSegment K ↔ (∃ p : E, K = {p}) ∨ ∃ a b : E, a ≠ b ∧ K = segment ℝ a b :=
  Iff.rfl

lemma IsPointOrProperSegment.nonempty {K : Set E} (hK : IsPointOrProperSegment K) : K.Nonempty := by
  rcases hK with ⟨p, rfl⟩ | ⟨a, b, _, rfl⟩
  · exact singleton_nonempty p
  · exact ⟨a, left_mem_segment ℝ a b⟩

lemma IsPointOrProperSegment.convex {K : Set E} (hK : IsPointOrProperSegment K) : Convex ℝ K := by
  rcases hK with ⟨p, rfl⟩ | ⟨a, b, _, rfl⟩
  · exact convex_singleton p
  · exact convex_segment a b

lemma IsPointOrProperSegment.isConnected [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsPointOrProperSegment K) : IsConnected K :=
  hK.convex.isConnected hK.nonempty

lemma IsPointOrProperSegment.isCompact [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsPointOrProperSegment K) : IsCompact K := by
  rcases hK with ⟨p, rfl⟩ | ⟨a, b, _, rfl⟩
  · exact isCompact_singleton
  · rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)

lemma IsPointOrProperSegment.isClosed [TopologicalSpace E] [T2Space E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsPointOrProperSegment K) : IsClosed K :=
  hK.isCompact.isClosed

lemma IsPointOrProperSegment.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) {K : Set E} (hK : IsPointOrProperSegment K) :
    IsPointOrProperSegment (e '' K) := by
  rcases hK with ⟨p, rfl⟩ | ⟨a, b, hab, rfl⟩
  · exact Or.inl ⟨e p, image_singleton⟩
  · exact Or.inr ⟨e a, e b, e.injective.ne hab, image_segment ℝ e.toAffineMap a b⟩

lemma IsPointOrProperSegment.image_linearEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) {K : Set E} (hK : IsPointOrProperSegment K) :
    IsPointOrProperSegment (e '' K) :=
  hK.image_affineEquiv e.toAffineEquiv

lemma IsPointOrProperSegment.vadd_set (v : E) {K : Set E} (hK : IsPointOrProperSegment K) :
    IsPointOrProperSegment (v +ᵥ K) := by
  have h : v +ᵥ K = (AffineEquiv.constVAdd ℝ E v) '' K := by
    ext y; simp only [mem_vadd_set, mem_image, AffineEquiv.constVAdd_apply]
  rw [h]; exact hK.image_affineEquiv (AffineEquiv.constVAdd ℝ E v)

lemma isPointOrProperSegment_iff_exists_segment {K : Set E} :
    IsPointOrProperSegment K ↔ ∃ a b : E, K = segment ℝ a b := by
  constructor
  · rintro (⟨p, rfl⟩ | ⟨a, b, _, rfl⟩)
    · exact ⟨p, p, (segment_same ℝ p).symm⟩
    · exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    by_cases hab : a = b
    · exact Or.inl ⟨a, by rw [hab, segment_same]⟩
    · exact Or.inr ⟨a, b, hab, rfl⟩

/-- Non-vacuity witness for `Convex.IsPointOrProperSegment` on a nontrivial real vector space. -/
theorem exists_isPointOrProperSegment :
    ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E) (_ : Module ℝ E) (K : Set E),
      IsPointOrProperSegment K :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, segment ℝ (0, 0) (1, 0),
    Or.inr ⟨(0, 0), (1, 0), fun h ↦ zero_ne_one (congrArg Prod.fst h), rfl⟩⟩

/-- Non-tautology witness for `Convex.IsPointOrProperSegment` on a nontrivial real vector space. -/
theorem exists_not_isPointOrProperSegment :
    ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E) (_ : Module ℝ E) (K : Set E),
      ¬ IsPointOrProperSegment K :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ∅, fun h ↦ not_nonempty_empty h.nonempty⟩

end PointOrProperSegment

/-! ### 2. General convex-body boundary toolkit -/

section GeneralToolkit

/-- Along an affine line $t \mapsto p + t d$ in a topological real vector space, if $p + t_1 d \in
\mathrm{int}(K)$ and $p + t_2 d \in K$ for convex $K$, then $p + t d \in \mathrm{int}(K)$ for
every $t$ strictly between $t_1$ and $t_2$. -/
theorem line_mem_interior_of_between {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]
    {K : Set E} (hK_conv : Convex ℝ K) {p d : E} {t₁ t₂ t : ℝ}
    (h₁ : p + t₁ • d ∈ interior K) (h₂ : p + t₂ • d ∈ K)
    (hbtw : (t₁ < t ∧ t < t₂) ∨ (t₂ < t ∧ t < t₁)) :
    p + t • d ∈ interior K := by
  have hne : t₁ ≠ t₂ := by rcases hbtw with ⟨h, h'⟩ | ⟨h, h'⟩ <;> linarith
  let a : ℝ := (t - t₂) / (t₁ - t₂)
  let b : ℝ := (t₁ - t) / (t₁ - t₂)
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_eq_iff (sub_ne_zero.mpr hne)]; ring
  have ha : 0 < a := by
    rcases hbtw with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hb : 0 ≤ b := by
    rcases hbtw with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (div_pos_of_neg_of_neg (by linarith) (by linarith)).le
    · exact (div_pos (by linarith) (by linarith)).le
  have hlin : a * t₁ + b * t₂ = t := by
    dsimp [a, b]
    calc (t - t₂) / (t₁ - t₂) * t₁ + (t₁ - t) / (t₁ - t₂) * t₂
        = ((t - t₂) * t₁ + (t₁ - t) * t₂) / (t₁ - t₂) := by ring
      _ = t := (div_eq_iff (sub_ne_zero.mpr hne)).mpr (by ring)
  have hcomb : a • (p + t₁ • d) + b • (p + t₂ • d) = p + t • d := by
    calc a • (p + t₁ • d) + b • (p + t₂ • d) = (a + b) • p + (a * t₁ + b * t₂) • d := by module
      _ = p + t • d := by rw [hab, hlin, one_smul]
  exact hcomb ▸ hK_conv.combo_interior_self_mem_interior h₁ h₂ ha hb hab

/-- Homeomorphism $x \mapsto c x + v$ on a real normed space for $c > 0$. -/
noncomputable def positiveHomothetyHomeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) (v : E) : E ≃ₜ E where
  toFun x := c • x + v
  invFun y := c⁻¹ • (y - v)
  left_inv x := by simp [hc.ne']
  right_inv y := by simp [hc.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =]
lemma positiveHomothetyHomeomorph_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (hc : 0 < c) (v x : E) :
    positiveHomothetyHomeomorph c hc v x = c • x + v :=
  rfl

lemma convex_image_positiveHomothety {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : Convex ℝ D) (c : ℝ) (v : E) :
    Convex ℝ ((fun x : E ↦ c • x + v) '' D) := by
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ a b ha hb hab
  refine ⟨a • x₁ + b • x₂, hD hx₁ hx₂ ha hb hab, ?_⟩
  calc c • (a • x₁ + b • x₂) + v = c • (a • x₁ + b • x₂) + (a + b) • v := by rw [hab, one_smul]
    _ = a • (c • x₁ + v) + b • (c • x₂ + v) := by module

/-- For closed convex sets $D_1, D_2$ whose interiors meet,
$\overline{\mathrm{int}(D_1) \cap \mathrm{int}(D_2)} = D_1 \cap D_2$. -/
lemma closure_interior_inter_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D₁ D₂ : Set E} (hD₁_cl : IsClosed D₁) (hD₂_cl : IsClosed D₂)
    (hD₁_conv : Convex ℝ D₁) (hD₂_conv : Convex ℝ D₂)
    (hU_ne : (interior D₁ ∩ interior D₂).Nonempty) :
    closure (interior D₁ ∩ interior D₂) = D₁ ∩ D₂ := by
  rw [← interior_inter] at hU_ne ⊢
  exact ((hD₁_conv.inter hD₂_conv).closure_interior_eq_closure_of_nonempty_interior hU_ne).trans
    (hD₁_cl.inter hD₂_cl).closure_eq

/-- From an interior point $p \in \mathrm{int}(K)$ of a compact convex set $K$ in a real normed
space, any nonzero ray $\{p + s v : s \ge 0\}$ exits $K$ at a unique positive parameter $t > 0$
with $p + t v \in \partial K$, stays in $\mathrm{int}(K)$ for $0 \le s < t$, lies outside $K$ for
$s > t$, and meets $K$ in the closed segment $[p, p + t v]$. -/
theorem ray_frontier_spec_of_mem_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {p v : V} (hp : p ∈ interior K) (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • v ∈ frontier K ∧
      (∀ s : ℝ, 0 ≤ s → s < t → p + s • v ∈ interior K) ∧
      (∀ s : ℝ, t < s → p + s • v ∉ K) ∧
      K ∩ {x : V | ∃ s : ℝ, 0 ≤ s ∧ x = p + s • v} = segment ℝ p (p + t • v) := by
  let φ : ℝ → V := fun s ↦ p + s • v
  have hφ_cont : Continuous φ := by fun_prop
  let I : Set ℝ := {s : ℝ | 0 ≤ s ∧ φ s ∈ K}
  have h0I : (0 : ℝ) ∈ I := ⟨le_rfl, by simpa [φ] using interior_subset hp⟩
  have hI_bdd : Bornology.IsBounded I := by
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall p
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R / ‖v‖, fun s hs ↦ ?_⟩
    have hsK : p + s • v ∈ closedBall p R := hR hs.2
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hsK
    rw [mem_closedBall, Real.dist_0_eq_abs]
    exact (le_div_iff₀ (norm_pos_iff.mpr hv)).mpr hsK
  have hI_comp : IsCompact I :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_Ici.inter (hK_comp.isClosed.preimage hφ_cont))
      hI_bdd
  let t : ℝ := sSup I
  have ht_mem : t ∈ I := hI_comp.sSup_mem ⟨0, h0I⟩
  have ht_pos : 0 < t := by
    have h0_pre : (0 : ℝ) ∈ φ ⁻¹' interior K := by simpa [φ] using hp
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage hφ_cont).mem_nhds h0_pre)
    have hε2 : ε / 2 ∈ I := ⟨(half_pos hε).le, interior_subset (hball (by
      rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε))⟩
    exact (half_pos hε).trans_le (le_csSup hI_comp.bddAbove hε2)
  have hgt_not : ∀ s : ℝ, t < s → φ s ∉ K := fun s hs hsK ↦
    hs.not_ge (le_csSup hI_comp.bddAbove ⟨(ht_pos.trans hs).le, hsK⟩)
  have hlt_int : ∀ s : ℝ, 0 ≤ s → s < t → φ s ∈ interior K := fun s hs0 hst ↦ by
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simpa [φ] using hp
    · exact line_mem_interior_of_between hK_conv (by simpa using hp) ht_mem.2 (Or.inl ⟨hs_pos, hst⟩)
  have ht_front : φ t ∈ frontier K := ⟨subset_closure ht_mem.2, fun ht_int ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.preimage hφ_cont).mem_nhds ht_int)
    exact hgt_not (t + ε / 2) (by linarith) (interior_subset (hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)))⟩
  refine ⟨t, ht_pos, ht_front, hlt_int, hgt_not, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxK, s, hs0, rfl⟩
    refine ⟨1 - s / t, s / t,
      sub_nonneg.mpr ((div_le_one ht_pos).mpr (le_csSup hI_comp.bddAbove ⟨hs0, hxK⟩)),
      div_nonneg hs0 ht_pos.le, sub_add_cancel 1 _, ?_⟩
    rw [smul_add, smul_smul, div_mul_cancel₀ s ht_pos.ne']; module
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hK_conv (interior_subset hp) ht_mem.2 ha hb hab, b * t, mul_nonneg hb ht_pos.le, ?_⟩
    rw [eq_sub_of_add_eq hab, smul_add, smul_smul]; module

/-- Every ray from an interior point $p \in \mathrm{int}(K)$ of a compact convex set $K$ in a real
normed space in a nonzero direction $v \ne 0$ intersects $\partial K$ at a unique positive
parameter. -/
theorem existsUnique_ray_frontier_of_mem_interior {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set V} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {p v : V} (hp : p ∈ interior K) (hv : v ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ p + t • v ∈ frontier K := by
  obtain ⟨t, ht_pos, ht_front, hlt_int, hgt_not, _⟩ :=
    ray_frontier_spec_of_mem_interior hK_comp hK_conv hp hv
  refine ⟨t, ⟨ht_pos, ht_front⟩, fun s ⟨hs_pos, hs_front⟩ ↦ ?_⟩
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact False.elim (hs_front.2 (hlt_int s hs_pos.le hlt))
  · exact heq
  · exact False.elim (hgt_not s hgt (hK_comp.isClosed.frontier_subset hs_front))

/-- Any line through an interior point $p \in \mathrm{int}(K)$ of a compact convex set $K$ in a
real normed space meets $K$ in a closed line segment $[p + t_1 d, p + t_2 d]$ with $t_1 < 0 < t_2$
and meets $\partial K$ precisely in its two endpoints $\{p + t_1 d, p + t_2 d\}$. -/
theorem line_inter_eq_segment_of_mem_interior {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set V} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {p d : V} (hp : p ∈ interior K) (hd : d ≠ 0) :
    ∃ t₁ t₂ : ℝ, t₁ < 0 ∧ 0 < t₂ ∧
      K ∩ {x : V | ∃ t : ℝ, x = p + t • d} = segment ℝ (p + t₁ • d) (p + t₂ • d) ∧
      frontier K ∩ {x : V | ∃ t : ℝ, x = p + t • d} = {p + t₁ • d, p + t₂ • d} := by
  obtain ⟨r₂, hr₂_pos, hr₂_front, hr₂_int, hr₂_out, _⟩ :=
    ray_frontier_spec_of_mem_interior hK_comp hK_conv hp hd
  obtain ⟨r₁, hr₁_pos, hr₁_front, hr₁_int, hr₁_out, _⟩ :=
    ray_frontier_spec_of_mem_interior hK_comp hK_conv hp (neg_ne_zero.mpr hd)
  have hneg : ∀ s : ℝ, p + s • (-d) = p + (-s) • d := fun s ↦ by rw [smul_neg, neg_smul]
  refine ⟨-r₁, r₂, neg_lt_zero.mpr hr₁_pos, hr₂_pos, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hxK, t, rfl⟩
    have ht_le : t ≤ r₂ := by by_contra! hgt; exact hr₂_out t hgt hxK
    have ht_ge : -r₁ ≤ t := by
      by_contra! hlt; exact hr₁_out (-t) (by linarith) (by simpa [hneg] using hxK)
    have hden : 0 < r₂ - (-r₁) := by linarith
    refine ⟨(r₂ - t) / (r₂ - -r₁), (t - -r₁) / (r₂ - -r₁), div_nonneg (by linarith) hden.le,
      div_nonneg (by linarith) hden.le, by rw [← add_div, div_eq_iff hden.ne']; ring, ?_⟩
    have h1 : (r₂ - t) / (r₂ - -r₁) + (t - -r₁) / (r₂ - -r₁) = 1 := by
      rw [← add_div, div_eq_iff hden.ne']; ring
    have h2 : (r₂ - t) / (r₂ - -r₁) * -r₁ + (t - -r₁) / (r₂ - -r₁) * r₂ = t := by
      calc (r₂ - t) / (r₂ - -r₁) * -r₁ + (t - -r₁) / (r₂ - -r₁) * r₂
          = ((r₂ - t) * -r₁ + (t - -r₁) * r₂) / (r₂ - -r₁) := by ring
        _ = t := (div_eq_iff hden.ne').mpr (by ring)
    calc ((r₂ - t) / (r₂ - -r₁)) • (p + (-r₁) • d) + ((t - -r₁) / (r₂ - -r₁)) • (p + r₂ • d)
        = ((r₂ - t) / (r₂ - -r₁) + (t - -r₁) / (r₂ - -r₁)) • p +
          ((r₂ - t) / (r₂ - -r₁) * -r₁ + (t - -r₁) / (r₂ - -r₁) * r₂) • d := by module
      _ = p + t • d := by rw [h1, h2, one_smul]
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨hK_conv (hK_comp.isClosed.frontier_subset (by simpa [hneg] using hr₁_front))
      (hK_comp.isClosed.frontier_subset hr₂_front) ha hb hab, a * (-r₁) + b * r₂, ?_⟩
    calc a • (p + (-r₁) • d) + b • (p + r₂ • d) = (a + b) • p + (a * (-r₁) + b * r₂) • d := by
          module
      _ = p + (a * (-r₁) + b * r₂) • d := by rw [hab, one_smul]
  · rintro x ⟨hx_front, t, rfl⟩
    have hxK : p + t • d ∈ K := hK_comp.isClosed.frontier_subset hx_front
    rcases le_or_gt 0 t with ht0 | ht0
    · rcases lt_trichotomy t r₂ with hlt | rfl | hgt
      · exact False.elim (hx_front.2 (hr₂_int t ht0 hlt))
      · exact Or.inr rfl
      · exact False.elim (hr₂_out t hgt hxK)
    · rcases lt_trichotomy (-t) r₁ with hlt | heq | hgt
      · exact False.elim (hx_front.2 (by simpa [hneg] using hr₁_int (-t) (by linarith) hlt))
      · exact Or.inl (by rw [show t = -r₁ by linarith])
      · exact False.elim (hr₁_out (-t) hgt (by simpa [hneg] using hxK))
  · rintro x (rfl | rfl)
    · exact ⟨by simpa [hneg] using hr₁_front, -r₁, rfl⟩
    · exact ⟨hr₂_front, r₂, rfl⟩

/-- Distinct positive homotheties of a compact convex set in a real normed space have distinct
boundaries. -/
theorem frontier_ne_frontier_homothety_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K K' : Set V} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {c : V} {r : ℝ} (hr : 0 < r)
    (hK' : K' = (fun x : V ↦ c + r • x) '' K) (hne : K' ≠ K) :
    frontier K ≠ frontier K' := by
  intro heq
  let φ := positiveHomothetyHomeomorph r hr c
  have hK'_φ : K' = φ '' K := by rw [hK']; exact image_congr fun x _ ↦ by simp [φ, add_comm]
  have hfront' : frontier K' = φ '' frontier K := by rw [hK'_φ, ← φ.image_frontier]
  rcases (interior K).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · have hK'_cl : IsClosed K' := (hK'_φ ▸ hK_comp.image φ.continuous).isClosed
    have hemp' : interior K' = ∅ := by rw [hK'_φ, ← φ.image_interior, hemp, image_empty]
    exact hne (by simpa [frontier, hK_comp.isClosed.closure_eq, hK'_cl.closure_eq, hemp,
      hemp'] using heq.symm)
  · rcases subsingleton_or_nontrivial V with hsub | ⟨⟨u₁, u₂, hu12⟩⟩
    · apply hne; rw [hK']; ext y; simp only [mem_image]
      exact ⟨fun ⟨x, hx, _⟩ ↦ Subsingleton.elim x y ▸ hx, fun hy ↦ ⟨y, hy, Subsingleton.elim _ _⟩⟩
    · obtain ⟨t₁, t₂, ht₁, ht₂, _, hfront_line⟩ :=
        line_inter_eq_segment_of_mem_interior hK_comp hK_conv hp (sub_ne_zero.mpr hu12)
      have hx₁ : p + t₁ • (u₁ - u₂) ∈ frontier K := (hfront_line.symm.subset (Or.inl rfl)).1
      have hx₂ : p + t₂ • (u₁ - u₂) ∈ frontier K := (hfront_line.symm.subset (Or.inr rfl)).1
      have hS_bdd : Bornology.IsBounded (frontier K) :=
        hK_comp.isBounded.subset hK_comp.isClosed.frontier_subset
      by_cases hr1 : r = 1
      · subst hr1
        have hc0 : c ≠ 0 := fun hc0 ↦ hne (by rw [hK', hc0]; simp)
        have hstep : ∀ y ∈ frontier K, c + y ∈ frontier K := fun y hy ↦ by
          rw [heq, hfront']; exact ⟨y, hy, by simp [φ, add_comm]⟩
        have hiter : ∀ n : ℕ, p + t₁ • (u₁ - u₂) + (n : ℝ) • c ∈ frontier K := fun n ↦ by
          induction n with
          | zero => simpa using hx₁
          | succ k ih =>
            rw [show p + t₁ • (u₁ - u₂) + ((k + 1 : ℕ) : ℝ) • c =
              c + (p + t₁ • (u₁ - u₂) + (k : ℝ) • c) by push_cast; rw [add_smul, one_smul]; abel]
            exact hstep _ ih
        obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (p + t₁ • (u₁ - u₂))
        obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖c‖)
        have hmem := hR (hiter n)
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg n)] at hmem
        linarith [(div_lt_iff₀ (norm_pos_iff.mpr hc0)).mp hn]
      · have hdist_φ : ∀ x y : V, dist (φ x) (φ y) = r * dist x y := fun x y ↦ by
          simp only [φ, positiveHomothetyHomeomorph_apply, dist_eq_norm, add_sub_add_right_eq_sub,
            ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        have hd_pos : 0 < Metric.diam (frontier K) := by
          have hne12 : p + t₁ • (u₁ - u₂) ≠ p + t₂ • (u₁ - u₂) := fun h ↦
            (sub_ne_zero.mpr (ht₁.trans ht₂).ne) ((smul_eq_zero.mp (by
              rw [sub_smul, sub_eq_zero]; exact add_left_cancel h)).resolve_right
              (sub_ne_zero.mpr hu12))
          exact (dist_pos.mpr hne12).trans_le (Metric.dist_le_diam_of_mem hS_bdd hx₁ hx₂)
        let d := Metric.diam (frontier K)
        have hle₁ : d ≤ r * d := by
          change Metric.diam (frontier K) ≤ r * d
          rw [heq, hfront']
          refine Metric.diam_le_of_forall_dist_le (mul_nonneg hr.le Metric.diam_nonneg) ?_
          rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          rw [hdist_φ]
          exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hS_bdd hx hy) hr.le
        have hinv : d ≤ r⁻¹ * d := by
          refine Metric.diam_le_of_forall_dist_le
            (mul_nonneg (inv_pos.mpr hr).le Metric.diam_nonneg) fun x hx y hy ↦ ?_
          have hφx : φ x ∈ frontier K := heq ▸ hfront' ▸ mem_image_of_mem φ hx
          have hφy : φ y ∈ frontier K := heq ▸ hfront' ▸ mem_image_of_mem φ hy
          have hφ_le := Metric.dist_le_diam_of_mem hS_bdd hφx hφy
          rw [hdist_φ] at hφ_le
          calc dist x y = r⁻¹ * (r * dist x y) := by rw [inv_mul_cancel_left₀ hr.ne']
            _ ≤ r⁻¹ * d := mul_le_mul_of_nonneg_left hφ_le (inv_pos.mpr hr).le
        have hle₂ : r * d ≤ d := by
          calc r * d ≤ r * (r⁻¹ * d) := mul_le_mul_of_nonneg_left hinv hr.le
            _ = d := by rw [mul_inv_cancel_left₀ hr.ne']
        exact hr1 (mul_right_cancel₀ hd_pos.ne' (by linarith : r * d = 1 * d))

private lemma compact_convex_real_eq_empty_or_isPointOrProperSegment {I : Set ℝ}
    (hI_comp : IsCompact I) (hI_conv : Convex ℝ I) :
    I = ∅ ∨ IsPointOrProperSegment I := by
  rcases I.eq_empty_or_nonempty with rfl | hI_ne
  · exact Or.inl rfl
  · right
    let a : ℝ := sInf I; let b : ℝ := sSup I
    have ha : a ∈ I := hI_comp.sInf_mem hI_ne
    have hb : b ∈ I := hI_comp.sSup_mem hI_ne
    have hab_le : a ≤ b := csInf_le hI_comp.bddBelow hb
    have hI_eq : I = segment ℝ a b := by
      rw [segment_eq_Icc hab_le]
      refine Subset.antisymm (fun x hx ↦ ⟨csInf_le hI_comp.bddBelow hx,
        le_csSup hI_comp.bddAbove hx⟩) ?_
      rw [← segment_eq_Icc hab_le]; exact hI_conv.segment_subset ha hb
    by_cases hab : a = b
    · exact Or.inl ⟨a, by rw [hI_eq, hab, segment_same]⟩
    · exact Or.inr ⟨a, b, hab, hI_eq⟩

/-- Any compact convex subset of a real normed space contained in a line is empty, a singleton, or
a proper closed line segment. -/
theorem compact_convex_subset_line_eq_empty_or_isPointOrProperSegment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (p₀ d : E)
    (hK_sub : K ⊆ {x : E | ∃ t : ℝ, t • d + p₀ = x}) :
    K = ∅ ∨ IsPointOrProperSegment K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact Or.inl rfl
  by_cases hd : d = 0
  · refine Or.inr (Or.inl ⟨p₀, Subset.antisymm (fun x hx ↦ ?_) ?_⟩)
    · obtain ⟨t, rfl⟩ := hK_sub hx; simp [hd]
    · obtain ⟨x₀, hx₀⟩ := hK_ne; obtain ⟨t, rfl⟩ := hK_sub hx₀; simpa [hd] using hx₀
  · let φ : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p₀ (d + p₀)
    have hφ_apply : ∀ t : ℝ, φ t = t • d + p₀ := fun t ↦ by
      simp [φ, AffineMap.lineMap_apply_module']
    have hφ_inj : Function.Injective φ := fun t₁ t₂ h ↦ by
      have h1 : t₁ • d + p₀ = t₂ • d + p₀ := by simpa [hφ_apply] using h
      have hsub : (t₁ - t₂) • d = 0 := by rw [sub_smul, sub_eq_zero]; exact add_right_cancel h1
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hd)
    let I : Set ℝ := φ ⁻¹' K
    have hK_img : K = φ '' I := Subset.antisymm (fun x hx ↦ let ⟨t, ht⟩ := hK_sub hx
      ⟨t, by simpa [I, hφ_apply, ht] using hx, ht ▸ hφ_apply t⟩) (image_preimage_subset φ K)
    have hφ_cont : Continuous φ := by
      rw [show (φ : ℝ → E) = fun t : ℝ ↦ t • d + p₀ from funext hφ_apply]; fun_prop
    have hI_bdd : Bornology.IsBounded I := by
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall p₀
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R / ‖d‖, fun t ht ↦ ?_⟩
      have htK : t • d + p₀ ∈ closedBall p₀ R := hR (by simpa [I, hφ_apply] using ht)
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at htK
      rw [mem_closedBall, Real.dist_0_eq_abs]
      exact (le_div_iff₀ (norm_pos_iff.mpr hd)).mpr htK
    have hI_comp : IsCompact I :=
      Metric.isCompact_of_isClosed_isBounded (hK_comp.isClosed.preimage hφ_cont) hI_bdd
    have hI_conv : Convex ℝ I := hK_conv.affine_preimage φ
    rcases compact_convex_real_eq_empty_or_isPointOrProperSegment hI_comp hI_conv with
      hI_emp | ⟨t₀, ht₀⟩ | ⟨a, b, hab, hseg⟩
    · exact Or.inl (by rw [hK_img, hI_emp, image_empty])
    · exact Or.inr (Or.inl ⟨φ t₀, by rw [hK_img, ht₀, image_singleton]⟩)
    · exact Or.inr (Or.inr ⟨φ a, φ b, hφ_inj.ne hab, by rw [hK_img, hseg, image_segment ℝ φ a b]⟩)

/-- Any collinear compact convex subset of a real normed space is empty, a singleton, or a proper
closed line segment. -/
theorem compact_convex_collinear_eq_empty_or_isPointOrProperSegment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_col : Collinear ℝ K) :
    K = ∅ ∨ IsPointOrProperSegment K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact Or.inl rfl
  · rw [collinear_iff_of_mem hp₀] at hK_col
    obtain ⟨d, hd⟩ := hK_col
    exact compact_convex_subset_line_eq_empty_or_isPointOrProperSegment hK_comp hK_conv p₀ d
      fun x hx ↦ let ⟨t, ht⟩ := hd x hx; ⟨t, ht.symm⟩

/-- For any closed subset $C$ of the unit sphere $S(0, 1)$ in a real inner product space $E$, the
closure of the convex hull of $C$ intersects $S(0, 1)$ precisely in $C$. -/
theorem closure_convexHull_inter_sphere_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_closed : IsClosed C)
    (hC_sub : C ⊆ sphere (0 : E) 1) :
    closure (convexHull ℝ C) ∩ sphere (0 : E) 1 = C := by
  refine Subset.antisymm (fun x ⟨hx_cl, hx_sph⟩ ↦ ?_)
    (fun x hx ↦ ⟨subset_closure (subset_convexHull ℝ C hx), hC_sub hx⟩)
  by_contra hxC
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hC_closed.isOpen_compl.mem_nhds hxC)
  have hx_norm : ‖x‖ = 1 := by simpa using hx_sph
  let H : Set E := {z : E | ⟪z, x⟫ ≤ 1 - ε ^ 2 / 2}
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hH_conv : Convex ℝ H := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    simp only [H, mem_ofPred_eq, inner_add_left, inner_smul_left,
      RCLike.conj_to_real] at hz₁ hz₂ ⊢
    nlinarith
  have hCH : C ⊆ H := fun c hc ↦ by
    have hc_norm : ‖c‖ = 1 := by simpa using hC_sub hc
    have hdist : ε ≤ ‖c - x‖ := by
      by_contra hlt
      exact hball (by simpa [mem_ball, dist_eq_norm] using lt_of_not_ge hlt) hc
    have hsq : ε ^ 2 ≤ ‖c - x‖ ^ 2 := sq_le_sq' (by linarith) hdist
    have hsub := norm_sub_sq_real c x
    rw [hc_norm, hx_norm] at hsub
    simp only [H, mem_ofPred_eq]; linarith
  have hxH : x ∈ H := hH_closed.closure_subset_iff.mpr (convexHull_min hCH hH_conv) hx_cl
  simp only [H, mem_ofPred_eq, real_inner_self_eq_norm_sq, hx_norm, one_pow] at hxH
  nlinarith [sq_pos_of_pos hε]

/-- For any closed subset $C$ of the unit sphere $S(0, 1)$ in a real inner product space $E$, the
boundary $\partial(\mathrm{conv}(C))$ intersects $S(0, 1)$ precisely in $C$. -/
theorem frontier_convexHull_inter_sphere_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_closed : IsClosed C)
    (hC_sub : C ⊆ sphere (0 : E) 1) :
    frontier (convexHull ℝ C) ∩ sphere (0 : E) 1 = C := by
  refine Subset.antisymm
    ((inter_subset_inter_left _ frontier_subset_closure).trans
      (closure_convexHull_inter_sphere_eq hC_closed hC_sub).subset)
    (fun x hx ↦ ⟨⟨subset_closure (subset_convexHull ℝ C hx), fun hx_int ↦ ?_⟩, hC_sub hx⟩)
  have hx_ball : x ∈ ball (0 : E) 1 := by
    rw [← interior_closedBall (0 : E) one_ne_zero]
    exact interior_mono
      (convexHull_min (hC_sub.trans sphere_subset_closedBall) (convex_closedBall 0 1)) hx_int
  linarith [mem_ball.mp hx_ball, mem_sphere.mp (hC_sub hx)]

/-- For any closed subset $C$ of the boundary $\partial \overline{B}(0, 1)$ of the closed unit ball
in a real inner product space $E$, $\partial(\mathrm{conv}(C)) \cap \partial \overline{B}(0, 1) =
C$. -/
theorem frontier_convexHull_inter_frontier_closedBall_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {C : Set E} (hC_closed : IsClosed C)
    (hC_sub : C ⊆ frontier (closedBall (0 : E) 1)) :
    frontier (convexHull ℝ C) ∩ frontier (closedBall (0 : E) 1) = C := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · have h_univ : closedBall (0 : E) 1 = univ :=
      eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    have h_emp : frontier (closedBall (0 : E) 1) = ∅ := by rw [h_univ, frontier_univ]
    rw [h_emp] at hC_sub ⊢; rw [subset_empty_iff.mp hC_sub, inter_empty]
  · rw [frontier_closedBall (0 : E) one_ne_zero] at hC_sub ⊢
    exact frontier_convexHull_inter_sphere_eq hC_closed hC_sub

end GeneralToolkit

/-! ### 3. Planar frames, collinearity, and disjoint-interior homotheties -/

section PlanarFrames

/-- Linear automorphism of $\mathbb{R} \times \mathbb{R}$ sending $(1, 0) \mapsto u$ and
$(0, 1) \mapsto w$ when $\det(u, w) = u_1 w_2 - u_2 w_1 \ne 0$. -/
noncomputable def linearEquivOfDetNeZero (u w : ℝ × ℝ)
    (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun p := p.1 • u + p.2 • w
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' r p := by ext <;> dsimp <;> ring
  invFun z :=
    ((z.1 * w.2 - z.2 * w.1) / (u.1 * w.2 - u.2 * w.1),
     (u.1 * z.2 - u.2 * z.1) / (u.1 * w.2 - u.2 * w.1))
  left_inv p := by ext <;> (dsimp; rw [div_eq_iff hdet]; ring)
  right_inv z := by
    ext <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring

@[simp, grind =]
lemma linearEquivOfDetNeZero_apply (u w : ℝ × ℝ) (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0)
    (p : ℝ × ℝ) :
    linearEquivOfDetNeZero u w hdet p = p.1 • u + p.2 • w :=
  rfl

@[simp, grind =]
lemma linearEquivOfDetNeZero_symm_apply (u w : ℝ × ℝ) (hdet : u.1 * w.2 - u.2 * w.1 ≠ 0)
    (z : ℝ × ℝ) :
    (linearEquivOfDetNeZero u w hdet).symm z =
      ((z.1 * w.2 - z.2 * w.1) / (u.1 * w.2 - u.2 * w.1),
       (u.1 * z.2 - u.2 * z.1) / (u.1 * w.2 - u.2 * w.1)) :=
  rfl

/-- Homeomorphism underlying a linear automorphism of $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def homeomorphOfLinearEquivProd (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := e.toEquiv
  continuous_toFun := by exact e.toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := by exact e.symm.toLinearMap.continuous_of_finiteDimensional

@[simp, grind =]
lemma homeomorphOfLinearEquivProd_apply (e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (p : ℝ × ℝ) :
    homeomorphOfLinearEquivProd e p = e p :=
  rfl

/-- Every convex subset of $\mathbb{R} \times \mathbb{R}$ with empty interior is collinear. -/
theorem collinear_of_convex_of_interior_eq_empty_prod {K : Set (ℝ × ℝ)}
    (hK_conv : Convex ℝ K) (hK_int : interior K = ∅) :
    Collinear ℝ K := by
  by_contra hnot_col
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact hnot_col (collinear_empty ℝ (ℝ × ℝ))
  rw [collinear_iff_of_mem hp] at hnot_col
  push Not at hnot_col
  obtain ⟨a, haK, hap⟩ := hnot_col 0
  have ha_ne : a ≠ p := fun h ↦ hap 0 (by simp [h])
  let u : ℝ × ℝ := a - p
  obtain ⟨b, hbK, hbu⟩ := hnot_col u
  let w : ℝ × ℝ := b - p
  have hdet : u.1 * w.2 - u.2 * w.1 ≠ 0 := by
    intro h0
    have hu_ne : u ≠ 0 := sub_ne_zero.mpr ha_ne
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := fun h2 ↦ hu_ne (Prod.ext hu1 h2)
      have hw1 : w.1 = 0 :=
        (mul_eq_zero.mp (by linear_combination -h0 + w.2 * hu1 : u.2 * w.1 = 0)).resolve_left hu2
      refine hbu (w.2 / u.2) (Prod.ext (by simp [u, w, hu1, sub_eq_zero.mp hw1]) ?_)
      have hcan := div_mul_cancel₀ w.2 hu2
      simp only [vadd_eq_add]; dsimp [u, w] at hcan ⊢; linarith
    · refine hbu (w.1 / u.1) (Prod.ext ?_ ?_)
      · have hcan := div_mul_cancel₀ w.1 hu1
        simp only [vadd_eq_add]; dsimp [u, w] at hcan ⊢; linarith
      · have hw2 : w.2 = (w.1 / u.1) * u.2 := by rw [div_mul_eq_mul_div, eq_div_iff hu1]; linarith
        simp only [vadd_eq_add]; dsimp [u, w] at hw2 ⊢; linarith
  let e := linearEquivOfDetNeZero u w hdet
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  have hT_open : IsOpen T := (isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)
  have he_symm_cont : Continuous fun z : ℝ × ℝ ↦ e.symm (z - p) := by
    change Continuous fun z : ℝ × ℝ ↦ (linearEquivOfDetNeZero u w hdet).symm (z - p)
    simp only [linearEquivOfDetNeZero_symm_apply]; fun_prop
  let U : Set (ℝ × ℝ) := (fun z : ℝ × ℝ ↦ e.symm (z - p)) ⁻¹' T
  have hU_sub : U ⊆ K := fun z hz ↦ by
    let q := e.symm (z - p)
    have hq : 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1 := hz
    have hsum_pos : 0 < q.1 + q.2 := by linarith
    have hz_eq : z = (1 - (q.1 + q.2)) • p + (q.1 + q.2) •
        ((q.1 / (q.1 + q.2)) • a + (q.2 / (q.1 + q.2)) • b) := by
      have heq : e q = z - p := e.apply_symm_apply (z - p)
      ext <;>
      · have hc := congrArg Prod.fst heq; have hd := congrArg Prod.snd heq
        dsimp [e, u, w] at hc hd ⊢; field_simp [hsum_pos.ne']; linarith
    rw [hz_eq]
    exact hK_conv hp (hK_conv haK hbK (div_nonneg hq.1.le hsum_pos.le)
      (div_nonneg hq.2.1.le hsum_pos.le) (by rw [← add_div, div_self hsum_pos.ne']))
      (by linarith) hsum_pos.le (sub_add_cancel 1 _)
  have hz₀_int : p + e (1 / 3, 1 / 3) ∈ interior K := mem_interior.mpr
    ⟨U, hU_sub, hT_open.preimage he_symm_cont, by
      rw [mem_preimage, add_sub_cancel_left, LinearEquiv.symm_apply_apply]; dsimp [T]; norm_num⟩
  rw [hK_int] at hz₀_int; exact hz₀_int

/-- Every convex subset with empty interior in a two-dimensional real normed space is collinear. -/
theorem collinear_of_convex_of_interior_eq_empty {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2) {K : Set V}
    (hK_conv : Convex ℝ K) (hK_int : interior K = ∅) :
    Collinear ℝ K := by
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hdim
  have hdim_prod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨e⟩ :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (hdim.trans hdim_prod.symm)
  have hint : interior (e.toLinearMap '' K) = ∅ := by
    rw [show e.toLinearMap '' K = e.toHomeomorph '' K from rfl, ← e.toHomeomorph.image_interior,
      hK_int, image_empty]
  have hcol :=
    collinear_of_convex_of_interior_eq_empty_prod (hK_conv.linear_image e.toLinearMap) hint
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ V
  rw [collinear_iff_of_mem (mem_image_of_mem e.toLinearMap hp₀)] at hcol
  rw [collinear_iff_of_mem hp₀]
  obtain ⟨w, hw⟩ := hcol
  refine ⟨e.symm w, fun q hq ↦ ?_⟩
  obtain ⟨r, hr⟩ := hw (e.toLinearMap q) (mem_image_of_mem e.toLinearMap hq)
  exact ⟨r, e.injective (by simpa [vadd_eq_add, map_add, map_smul] using hr)⟩

/-- If compact convex $D_1 \subseteq \mathbb{R} \times \mathbb{R}$ and $D_2 = c D_1 + v$ ($c > 0$)
have disjoint interiors, then $\partial D_1 \cap \partial D_2$ is empty, a singleton, or a proper
closed line segment. -/
theorem frontier_inter_eq_empty_or_seg_of_interior_inter_eq_empty {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁)
    {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ)
    (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ c • x + v) '' D₁)
    (hdisj : interior D₁ ∩ interior D₂ = ∅) :
    frontier D₁ ∩ frontier D₂ = ∅ ∨ IsPointOrProperSegment (frontier D₁ ∩ frontier D₂) := by
  let φ := positiveHomothetyHomeomorph c hc v
  have hD₂_φ : D₂ = φ '' D₁ := hD₂
  have hD₂_comp : IsCompact D₂ := hD₂_φ ▸ hD₁_comp.image φ.continuous
  have hD₂_conv : Convex ℝ D₂ := hD₂ ▸ convex_image_positiveHomothety hD₁_conv c v
  have hint₂ : interior D₂ = φ '' interior D₁ := by rw [hD₂_φ, ← φ.image_interior]
  have hfront_eq : frontier D₁ ∩ frontier D₂ = D₁ ∩ D₂ := by
    refine Subset.antisymm
      (inter_subset_inter hD₁_comp.isClosed.frontier_subset hD₂_comp.isClosed.frontier_subset)
      (fun x hx ↦ ?_)
    rcases (interior D₁).eq_empty_or_nonempty with hemp | hne
    · have hemp₂ : interior D₂ = ∅ := by rw [hint₂, hemp, image_empty]
      rw [frontier, frontier, hD₁_comp.isClosed.closure_eq, hD₂_comp.isClosed.closure_eq,
        hemp, hemp₂, sdiff_empty, sdiff_empty]
      exact hx
    · have hcl₁ : closure (interior D₁) = D₁ :=
        (hD₁_conv.closure_interior_eq_closure_of_nonempty_interior hne).trans
          hD₁_comp.isClosed.closure_eq
      have hcl₂ : closure (interior D₂) = D₂ :=
        (hD₂_conv.closure_interior_eq_closure_of_nonempty_interior (hint₂ ▸ hne.image φ)).trans
          hD₂_comp.isClosed.closure_eq
      refine ⟨⟨subset_closure hx.1, fun hx₁ ↦ ?_⟩, ⟨subset_closure hx.2, fun hx₂ ↦ ?_⟩⟩
      · obtain ⟨y, hy₁, hy₂⟩ :=
          mem_closure_iff.mp (hcl₂.symm ▸ hx.2) (interior D₁) isOpen_interior hx₁
        exact notMem_empty y (hdisj ▸ ⟨hy₁, hy₂⟩)
      · obtain ⟨y, hy₂, hy₁⟩ :=
          mem_closure_iff.mp (hcl₁.symm ▸ hx.1) (interior D₂) isOpen_interior hx₂
        exact notMem_empty y (hdisj ▸ ⟨hy₁, hy₂⟩)
  rw [hfront_eq]
  exact compact_convex_collinear_eq_empty_or_isPointOrProperSegment (hD₁_comp.inter hD₂_comp)
    (hD₁_conv.inter hD₂_conv)
    (collinear_of_convex_of_interior_eq_empty_prod (hD₁_conv.inter hD₂_conv)
      (by rw [interior_inter, hdisj]))

end PlanarFrames

/-! ### 4. Unit-scale translation case of Schäffer's theorem -/

section PlanarTranslation

private lemma open_bdd_convex_real_eq_Ioo {X : Set ℝ} (hX_open : IsOpen X) (hX_ne : X.Nonempty)
    (hX_bdd : Bornology.IsBounded X) (hX_conv : Convex ℝ X) :
    sInf X < sSup X ∧ X = Ioo (sInf X) (sSup X) := by
  have h_sub : X ⊆ Ioo (sInf X) (sSup X) := fun x hx ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hX_open.mem_nhds hx)
    have h1 : x - ε / 2 ∈ X := hball (by
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have h2 : x + ε / 2 ∈ X := hball (by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    exact ⟨lt_of_le_of_lt (csInf_le hX_bdd.bddBelow h1) (by linarith),
      lt_of_lt_of_le (by linarith) (le_csSup hX_bdd.bddAbove h2)⟩
  obtain ⟨x₀, hx₀⟩ := hX_ne
  refine ⟨(h_sub hx₀).1.trans (h_sub hx₀).2, Subset.antisymm h_sub (fun x hx ↦ ?_)⟩
  have ⟨a, haX, hax⟩ : ∃ a ∈ X, a < x := by
    by_contra! h; exact hx.1.not_ge (le_csInf ⟨x₀, hx₀⟩ h)
  have ⟨b, hbX, hxb⟩ : ∃ b ∈ X, x < b := by
    by_contra! h; exact hx.2.not_ge (csSup_le ⟨x₀, hx₀⟩ h)
  exact hX_conv.ordConnected.out haX hbX ⟨hax.le, hxb.le⟩

private lemma horizontal_combo_mem_interior {D₁ : Set (ℝ × ℝ)} (hD₁_conv : Convex ℝ D₁)
    {x₁ x₂ x y : ℝ} (h_in : (x₁, y) ∈ interior D₁) (h_mem : (x₂, y) ∈ D₁)
    (h_btw : (x₁ < x ∧ x < x₂) ∨ (x₂ < x ∧ x < x₁)) :
    (x, y) ∈ interior D₁ := by
  have h := line_mem_interior_of_between hD₁_conv (p := (0, y)) (d := (1, 0))
    (by simpa using h_in) (by simpa using h_mem) h_btw
  simpa using h

private lemma exists_pos_horizontal_mem_interior {D₁ : Set (ℝ × ℝ)} {x y : ℝ}
    (h : (x, y) ∈ interior D₁) (s : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ (x + s * δ, y) ∈ interior D₁ := by
  have h0 : (0 : ℝ) ∈ (fun t : ℝ ↦ (x + s * t, y)) ⁻¹' interior D₁ := by simpa using h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.preimage (by fun_prop)).mem_nhds h0)
  exact ⟨ε / 2, half_pos hε, hball (by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε)⟩

private lemma mem_frontier_inter_translate_unitX_iff {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_conv : Convex ℝ D₁) (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ x + (1, 0)) '' D₁)
    {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂) :
    p ∈ frontier D₁ ∩ frontier D₂ ↔ p.2 ∉ Prod.snd '' (interior D₁ ∩ interior D₂) := by
  let φ := positiveHomothetyHomeomorph 1 one_pos ((1 : ℝ), (0 : ℝ))
  have hD₂_φ : D₂ = φ '' D₁ := by rw [hD₂]; exact image_congr fun x _ ↦ by simp [φ]
  have hsub_mk : ∀ q : ℝ × ℝ, q - (1, 0) = (q.1 - 1, q.2) := fun q ↦ by ext <;> simp
  have hD₂_mem : ∀ q : ℝ × ℝ, q ∈ D₂ ↔ (q.1 - 1, q.2) ∈ D₁ := fun q ↦ by
    rw [hD₂, ← hsub_mk]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hq ↦ ⟨q - (1, 0), hq, sub_add_cancel _ _⟩⟩
  have hint₂_mem : ∀ q : ℝ × ℝ, q ∈ interior D₂ ↔ (q.1 - 1, q.2) ∈ interior D₁ := fun q ↦ by
    rw [hD₂_φ, ← φ.image_interior, ← hsub_mk]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [φ] using hx, fun hq ↦ ⟨q - (1, 0), hq, by simp [φ]⟩⟩
  rcases hp with ⟨hp₁, hp₂⟩
  have hp₂' : (p.1 - 1, p.2) ∈ D₁ := (hD₂_mem p).mp hp₂
  constructor
  · rintro ⟨⟨_, hnot₁⟩, ⟨_, hnot₂⟩⟩ ⟨p₀, ⟨hp₀₁, hp₀₂⟩, hp₀_snd⟩
    have hp₀₁' : (p₀.1, p.2) ∈ interior D₁ := by rw [← hp₀_snd]; exact hp₀₁
    have hp₀₂' : (p₀.1 - 1, p.2) ∈ interior D₁ := by rw [← hp₀_snd]; exact (hint₂_mem p₀).mp hp₀₂
    rcases lt_trichotomy p.1 p₀.1 with hlt | heq | hgt
    · exact hnot₁ (horizontal_combo_mem_interior hD₁_conv hp₀₁' hp₂' (Or.inr ⟨by linarith, hlt⟩))
    · rw [← heq] at hp₀₁'; exact hnot₁ hp₀₁'
    · exact hnot₂ <| (hint₂_mem p).mpr <|
        horizontal_combo_mem_interior hD₁_conv hp₀₂' hp₁ (Or.inl ⟨by linarith, by linarith⟩)
  · intro hy_not
    refine ⟨⟨subset_closure hp₁, fun hp_int₁ ↦ hy_not ?_⟩,
      ⟨subset_closure hp₂, fun hp_int₂ ↦ hy_not ?_⟩⟩
    · obtain ⟨δ, hδ, hq⟩ := exists_pos_horizontal_mem_interior hp_int₁ 1
      rw [one_mul] at hq
      exact ⟨(p.1 + δ / 2, p.2),
        ⟨horizontal_combo_mem_interior hD₁_conv hq hp₂' (Or.inr ⟨by linarith, by linarith⟩),
          (hint₂_mem _).mpr <|
            horizontal_combo_mem_interior hD₁_conv hq hp₂' (Or.inr ⟨by linarith, by linarith⟩)⟩,
        rfl⟩
    · obtain ⟨δ, hδ, hq⟩ := exists_pos_horizontal_mem_interior ((hint₂_mem p).mp hp_int₂) (-1)
      have hq' : (p.1 - 1 - δ, p.2) ∈ interior D₁ := by simpa [sub_eq_add_neg] using hq
      exact ⟨(p.1 - δ / 2, p.2),
        ⟨horizontal_combo_mem_interior hD₁_conv hq' hp₁ (Or.inl ⟨by linarith, by linarith⟩),
          (hint₂_mem _).mpr <|
            horizontal_combo_mem_interior hD₁_conv hq' hp₁ (Or.inl ⟨by linarith, by linarith⟩)⟩,
        rfl⟩

private lemma exists_disjoint_translate_unitX {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁)
    (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ x + (1, 0)) '' D₁)
    (hU_ne : (interior D₁ ∩ interior D₂).Nonempty) :
    ∃ K₁ K₂ : Set (ℝ × ℝ), Disjoint K₁ K₂ ∧ frontier D₁ ∩ frontier D₂ = K₁ ∪ K₂ ∧
      (K₁ = ∅ ∨ IsPointOrProperSegment K₁) ∧ (K₂ = ∅ ∨ IsPointOrProperSegment K₂) := by
  have hD₂_comp : IsCompact D₂ := hD₂ ▸ hD₁_comp.image (by fun_prop)
  have hD₂_conv : Convex ℝ D₂ :=
    (show D₂ = (fun x : ℝ × ℝ ↦ (1 : ℝ) • x + (1, 0)) '' D₁ by rw [hD₂]; simp) ▸
      convex_image_positiveHomothety hD₁_conv 1 (1, 0)
  let U : Set (ℝ × ℝ) := interior D₁ ∩ interior D₂
  let X : Set ℝ := Prod.snd '' U
  have hX_open : IsOpen X := isOpenMap_snd _ (isOpen_interior.inter isOpen_interior)
  have hX_conv : Convex ℝ X :=
    (hD₁_conv.interior.inter hD₂_conv.interior).linear_image (LinearMap.snd ℝ ℝ ℝ)
  have hX_bdd : Bornology.IsBounded X :=
    (hD₁_comp.image continuous_snd).isBounded.subset
      (image_mono (inter_subset_left.trans interior_subset))
  obtain ⟨hy₁₂, hX_eq⟩ := open_bdd_convex_real_eq_Ioo hX_open (hU_ne.image Prod.snd) hX_bdd hX_conv
  let y₁ : ℝ := sInf X; let y₂ : ℝ := sSup X
  have hcl_U : closure U = D₁ ∩ D₂ :=
    closure_interior_inter_eq hD₁_comp.isClosed hD₂_comp.isClosed hD₁_conv hD₂_conv hU_ne
  let K₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.2 = y₁}
  let K₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.2 = y₂}
  have hunion : frontier D₁ ∩ frontier D₂ = K₁ ∪ K₂ := by
    ext p; simp only [mem_inter_iff, mem_union, K₁, K₂, mem_ofPred_eq]
    constructor
    · intro hfront
      have hp_mem : p ∈ D₁ ∩ D₂ :=
        ⟨hD₁_comp.isClosed.frontier_subset hfront.1, hD₂_comp.isClosed.frontier_subset hfront.2⟩
      have hy_not : p.2 ∉ Ioo y₁ y₂ :=
        hX_eq ▸ (mem_frontier_inter_translate_unitX_iff hD₁_conv hD₂ hp_mem).mp hfront
      have hy_icc : p.2 ∈ Icc y₁ y₂ := by
        have hy_cl : p.2 ∈ closure X := image_closure_subset_closure_image continuous_snd
          (mem_image_of_mem Prod.snd (hcl_U.symm ▸ hp_mem))
        rwa [hX_eq, closure_Ioo hy₁₂.ne] at hy_cl
      rcases eq_or_lt_of_le hy_icc.1 with h1 | h1
      · exact Or.inl ⟨hp_mem, h1.symm⟩
      · rcases eq_or_lt_of_le hy_icc.2 with h2 | h2
        · exact Or.inr ⟨hp_mem, h2⟩
        · exact False.elim (hy_not ⟨h1, h2⟩)
    · rintro (⟨hp_mem, hy₁⟩ | ⟨hp_mem, hy₂⟩)
      · exact (mem_frontier_inter_translate_unitX_iff hD₁_conv hD₂ hp_mem).mpr
          (by rw [show Prod.snd '' (interior D₁ ∩ interior D₂) = X from rfl, hX_eq, hy₁]; simp [y₁])
      · exact (mem_frontier_inter_translate_unitX_iff hD₁_conv hD₂ hp_mem).mpr
          (by rw [show Prod.snd '' (interior D₁ ∩ interior D₂) = X from rfl, hX_eq, hy₂]; simp [y₂])
  have hdisj : Disjoint K₁ K₂ := by
    rw [disjoint_iff_inter_eq_empty]; ext p
    simp only [mem_inter_iff, K₁, K₂, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; exact hy₁₂.ne (h1.symm.trans h2)
  have hK_slice (y : ℝ) :
      {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.2 = y} = ∅ ∨
      IsPointOrProperSegment {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.2 = y} := by
    refine compact_convex_collinear_eq_empty_or_isPointOrProperSegment
      ((hD₁_comp.inter hD₂_comp).inter_right (isClosed_eq continuous_snd continuous_const))
      (fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ⟨(hD₁_conv.inter hD₂_conv) hp₁.1 hp₂.1 ha hb hab, ?_⟩) ?_
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp₁.2, hp₂.2]
      linear_combination y * hab
    · rcases ({p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.2 = y}).eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
      · rw [hemp]; exact collinear_empty ℝ (ℝ × ℝ)
      · rw [collinear_iff_of_mem hp₀]
        exact ⟨(1, 0), fun p hp ↦ ⟨p.1 - p₀.1, by ext <;> simp [hp.2, hp₀.2]⟩⟩
  exact ⟨K₁, K₂, hdisj, hunion, hK_slice y₁, hK_slice y₂⟩

/-- Unit-scale translation case of Schäffer's theorem on $\mathbb{R} \times \mathbb{R}$: for
compact convex $D_1 \subseteq \mathbb{R} \times \mathbb{R}$ and a nontrivial translate
$D_2 = D_1 + v$ ($v \ne 0$), $\partial D_1 \cap \partial D_2$ is the union of two disjoint sets,
each empty, a singleton, or a proper closed line segment. -/
theorem frontier_inter_translate_prod_eq_union_two_disjoint {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁) {v : ℝ × ℝ} (hv : v ≠ 0)
    (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ (1 : ℝ) • x + v) '' D₁) :
    ∃ K₁ K₂ : Set (ℝ × ℝ), Disjoint K₁ K₂ ∧ frontier D₁ ∩ frontier D₂ = K₁ ∪ K₂ ∧
      (K₁ = ∅ ∨ IsPointOrProperSegment K₁) ∧ (K₂ = ∅ ∨ IsPointOrProperSegment K₂) := by
  rcases (interior D₁ ∩ interior D₂).eq_empty_or_nonempty with hdisj | hU_ne
  · exact ⟨frontier D₁ ∩ frontier D₂, ∅, disjoint_bot_right, by simp,
      frontier_inter_eq_empty_or_seg_of_interior_inter_eq_empty hD₁_comp hD₁_conv one_pos v hD₂
        hdisj,
      Or.inl rfl⟩
  · have hdet : v.1 * v.1 - v.2 * (-v.2) ≠ 0 := fun h0 ↦ hv <| by
      have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have h2 : v.2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      exact Prod.ext h1 h2
    let e := linearEquivOfDetNeZero v (-v.2, v.1) hdet
    let he := homeomorphOfLinearEquivProd e.symm
    have he_v : e.symm v = (1, 0) :=
      e.injective (by rw [e.apply_symm_apply]; ext <;> simp [e])
    have hD₂'_eq : he '' D₂ = (fun x : ℝ × ℝ ↦ x + (1, 0)) '' (he '' D₁) := by
      rw [hD₂, ← image_comp, ← image_comp]
      exact image_congr fun x _ ↦ by simp [he, Function.comp_apply, map_add, he_v]
    have hU'_ne : (interior (he '' D₁) ∩ interior (he '' D₂)).Nonempty := by
      rw [← he.image_interior D₁, ← he.image_interior D₂, ← image_inter he.injective]
      exact hU_ne.image he
    obtain ⟨K₁', K₂', hdisj', hunion', hK₁', hK₂'⟩ :=
      exists_disjoint_translate_unitX (hD₁_comp.image he.continuous)
        (hD₁_conv.linear_image e.symm.toLinearMap) hD₂'_eq hU'_ne
    have hhe (S : Set (ℝ × ℝ)) : he '' S = e.symm '' S := rfl
    rw [(he.image_frontier D₁).symm, (he.image_frontier D₂).symm, hhe, hhe] at hunion'
    have h_id (S : Set (ℝ × ℝ)) : e '' (e.symm '' S) = S := e.toEquiv.image_symm_image S
    refine ⟨e '' K₁', e '' K₂',
      disjoint_iff_inter_eq_empty.mpr
        (by rw [← image_inter e.injective, hdisj'.inter_eq, image_empty]),
      by
        calc frontier D₁ ∩ frontier D₂
            = e '' (e.symm '' (frontier D₁ ∩ frontier D₂)) := (h_id _).symm
          _ = e '' (e.symm '' frontier D₁ ∩ e.symm '' frontier D₂) := by
              rw [image_inter e.symm.injective]
          _ = e '' (K₁' ∪ K₂') := by rw [hunion']
          _ = e '' K₁' ∪ e '' K₂' := image_union e K₁' K₂',
      hK₁'.imp (fun h ↦ by simp [h]) (fun h ↦ h.image_linearEquiv e),
      hK₂'.imp (fun h ↦ by simp [h]) (fun h ↦ h.image_linearEquiv e)⟩

/-- Unit-scale translation case of Schäffer's theorem in any two-dimensional real normed space:
for a nontrivial translate $v + K$ ($v \ne 0$) of a compact convex set $K \subseteq V$,
$\partial K \cap \partial(v + K)$ is the union of two disjoint sets, each of which is empty, a
singleton, or a proper closed line segment. -/
theorem frontier_inter_vadd_eq_union_two_disjoint {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2) {K : Set V}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {v : V} (hv : v ≠ 0) :
    ∃ K₁ K₂ : Set V, Disjoint K₁ K₂ ∧ frontier K ∩ frontier (v +ᵥ K) = K₁ ∪ K₂ ∧
      (K₁ = ∅ ∨ IsPointOrProperSegment K₁) ∧ (K₂ = ∅ ∨ IsPointOrProperSegment K₂) := by
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hdim
  have hdim_prod : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨e⟩ :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (hdim.trans hdim_prod.symm)
  let he := e.toHomeomorph
  have hD₂ : he '' (v +ᵥ K) = (fun x : ℝ × ℝ ↦ (1 : ℝ) • x + e v) '' (he '' K) := by
    ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add, one_smul]
    exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
              exact ⟨he x, ⟨x, hx, rfl⟩, by simp [he, map_add, add_comm]⟩,
      by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
         exact ⟨v + x, ⟨x, hx, rfl⟩, by simp [he, map_add, add_comm]⟩⟩
  obtain ⟨K₁', K₂', hdisj', hunion', hK₁', hK₂'⟩ :=
    frontier_inter_translate_prod_eq_union_two_disjoint (hK_comp.image he.continuous)
      (hK_conv.linear_image e.toLinearMap) (e.map_ne_zero_iff.mpr hv) hD₂
  have hhe (S : Set V) : he '' S = e '' S := rfl
  rw [(he.image_frontier K).symm, (he.image_frontier (v +ᵥ K)).symm, hhe, hhe] at hunion'
  have h_id (S : Set V) : e.symm.toLinearEquiv '' (e '' S) = S :=
    e.toLinearEquiv.toEquiv.symm_image_image S
  refine ⟨e.symm.toLinearEquiv '' K₁', e.symm.toLinearEquiv '' K₂',
    disjoint_iff_inter_eq_empty.mpr
      (by rw [← image_inter e.symm.toLinearEquiv.injective, hdisj'.inter_eq, image_empty]),
    by calc frontier K ∩ frontier (v +ᵥ K)
          = e.symm.toLinearEquiv '' (e '' (frontier K ∩ frontier (v +ᵥ K))) := (h_id _).symm
        _ = e.symm.toLinearEquiv '' (e '' frontier K ∩ e '' frontier (v +ᵥ K)) := by
            rw [image_inter e.injective]
        _ = e.symm.toLinearEquiv '' (K₁' ∪ K₂') := by rw [hunion']
        _ = e.symm.toLinearEquiv '' K₁' ∪ e.symm.toLinearEquiv '' K₂' := image_union _ K₁' K₂',
    hK₁'.imp (fun h ↦ by simp [h]) (fun h ↦ h.image_linearEquiv e.symm.toLinearEquiv),
    hK₂'.imp (fun h ↦ by simp [h]) (fun h ↦ h.image_linearEquiv e.symm.toLinearEquiv)⟩

end PlanarTranslation

end Convex
