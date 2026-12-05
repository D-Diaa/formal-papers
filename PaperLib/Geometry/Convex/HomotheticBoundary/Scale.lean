module

public import PaperLib.Geometry.Convex.HomotheticBoundary.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Schäffer's Theorem on Intersections of Homothetic Planar Convex Boundaries

Completes Schäffer's theorem on the boundary intersection of two homothetic compact convex bodies
in a two-dimensional real normed space (after J. J. Schäffer 1967 and R. D. Arthan 2010):

- **Classification**: `Convex.IsNoncollinearVee`, `Convex.IsAtMostTwoSegments` (with
  `isAtMostTwoSegments_iff_pointOrProperSegment` and `eq_pair_of_not_mem_proper_segment`), and
  `Convex.BoundaryInterOutcome` (`isAtMostTwoSegments_of_ne`, `exists_shape_of_ne`).
- **Main theorems**: `boundaryInterOutcome_frontier_homothety_prod`,
  `boundaryInterOutcome_frontier_homothety`, `isAtMostTwoSegments_frontier_homothety`,
  `boundaryInterOutcome_frontier_vadd`, `sphere_ne_sphere_of_ne`, `boundaryInterOutcome_sphere`,
  `isAtMostTwoSegments_sphere_inter`, `sphere_inter_eq_pair_of_not_mem_proper_segment`.
- **Witnesses**: $L^\infty$ unit square sharpness and non-vacuity / non-tautology witnesses.
-/

@[expose] public section

open Metric Set
open scoped Pointwise

namespace Convex

/-! ### 1. Connected components, `BoundaryInterOutcome`, and `IsAtMostTwoSegments` -/

section ConnectedComponents

variable {X : Type*} [TopologicalSpace X]

private lemma natCard_connectedComponents_of_isConnected {S : Set X} (hS : IsConnected S) :
    Nat.card (ConnectedComponents ↥S) = 1 :=
  have : ConnectedSpace ↥S := Subtype.connectedSpace hS
  let ⟨x⟩ := (inferInstance : Nonempty ↥S)
  Nat.card_eq_one_iff_exists.mpr ⟨x, fun y ↦ Subsingleton.elim y x⟩

private lemma connectedComponentIn_union_left {K₁ K₂ : Set X} (hdisj : Disjoint K₁ K₂)
    (hK₁_cl : IsClosed K₁) (hK₂_cl : IsClosed K₂) (hK₁_conn : IsConnected K₁)
    {x : X} (hx : x ∈ K₁) : connectedComponentIn (K₁ ∪ K₂) x = K₁ := by
  refine Subset.antisymm (fun y hy ↦ by_contra fun hy₁ ↦ ?_)
    (hK₁_conn.isPreconnected.subset_connectedComponentIn hx subset_union_left)
  obtain ⟨z, hz, hz₂, hz₁⟩ := isPreconnected_connectedComponentIn K₂ᶜ K₁ᶜ
    hK₂_cl.isOpen_compl hK₁_cl.isOpen_compl
    (fun z _ ↦ (em (z ∈ K₁)).imp (fun h hz₂ ↦ hdisj.le_bot ⟨h, hz₂⟩) id)
    ⟨x, mem_connectedComponentIn (mem_union_left K₂ hx), fun hx₂ ↦ hdisj.le_bot ⟨hx, hx₂⟩⟩
    ⟨y, hy, hy₁⟩
  exact (connectedComponentIn_subset (K₁ ∪ K₂) x hz).elim hz₁ hz₂

private lemma natCard_connectedComponents_union_eq_two {K₁ K₂ : Set X} (hdisj : Disjoint K₁ K₂)
    (hK₁_cl : IsClosed K₁) (hK₂_cl : IsClosed K₂) (hK₁_conn : IsConnected K₁)
    (hK₂_conn : IsConnected K₂) : Nat.card (ConnectedComponents ↥(K₁ ∪ K₂)) = 2 := by
  obtain ⟨x₁, hx₁⟩ := hK₁_conn.nonempty; obtain ⟨x₂, hx₂⟩ := hK₂_conn.nonempty
  let s₁ : ↥(K₁ ∪ K₂) := ⟨x₁, .inl hx₁⟩; let s₂ : ↥(K₁ ∪ K₂) := ⟨x₂, .inr hx₂⟩
  have hcc₂ : connectedComponentIn (K₁ ∪ K₂) x₂ = K₂ :=
    union_comm K₁ K₂ ▸ connectedComponentIn_union_left hdisj.symm hK₂_cl hK₁_cl hK₂_conn hx₂
  have hcc {y x : X} (hy : y ∈ K₁ ∪ K₂) (hx : x ∈ K₁ ∪ K₂)
      (hyx : y ∈ connectedComponentIn (K₁ ∪ K₂) x) :
      (⟨y, hy⟩ : ↥(K₁ ∪ K₂)) ∈ connectedComponent (⟨x, hx⟩ : ↥(K₁ ∪ K₂)) := by
    rw [connectedComponentIn_eq_image hx] at hyx
    rcases hyx with ⟨z, hz, hzy⟩; rwa [show z = ⟨y, hy⟩ from Subtype.ext hzy] at hz
  rw [Nat.card_eq_two_iff]
  refine ⟨(s₁ : ConnectedComponents ↥(K₁ ∪ K₂)), (s₂ : ConnectedComponents ↥(K₁ ∪ K₂)),
    fun heq ↦ hdisj.le_bot ⟨hx₁, hcc₂ ▸ (connectedComponentIn_eq_image (mem_union_right K₁ hx₂) ▸
      ⟨s₁, ConnectedComponents.coe_eq_coe'.mp heq, rfl⟩)⟩,
    Subset.antisymm (subset_univ _) fun c _ ↦ ?_⟩
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  exact hy.elim
    (fun hy₁ ↦ .inl <| ConnectedComponents.coe_eq_coe'.mpr <| hcc (.inl hy₁) (.inl hx₁)
      (by rwa [connectedComponentIn_union_left hdisj hK₁_cl hK₂_cl hK₁_conn hx₁]))
    (fun hy₂ ↦ .inr <| mem_singleton_iff.mpr <| ConnectedComponents.coe_eq_coe'.mpr <|
      hcc (.inr hy₂) (.inr hx₂) (hcc₂.symm ▸ hy₂))

end ConnectedComponents

section ClassificationPredicates

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A subset $K$ of a real vector space $E$ is a non-collinear vee if it is $[p, a] \cup [p, b]$
for two proper closed line segments sharing $p$ with $\{p, a, b\}$ non-collinear. -/
def IsNoncollinearVee (K : Set E) : Prop :=
  ∃ p a b : E, a ≠ p ∧ b ≠ p ∧ ¬ Collinear ℝ ({p, a, b} : Set E) ∧
    K = segment ℝ p a ∪ segment ℝ p b

lemma isNoncollinearVee_def (K : Set E) :
    IsNoncollinearVee K = (∃ p a b : E, a ≠ p ∧ b ≠ p ∧ ¬ Collinear ℝ ({p, a, b} : Set E) ∧
      K = segment ℝ p a ∪ segment ℝ p b) := rfl

@[simp, grind =] lemma isNoncollinearVee_iff {K : Set E} :
    IsNoncollinearVee K ↔ ∃ p a b : E, a ≠ p ∧ b ≠ p ∧ ¬ Collinear ℝ ({p, a, b} : Set E) ∧
      K = segment ℝ p a ∪ segment ℝ p b := Iff.rfl

/-- A subset $S$ of a real vector space $E$ is a union of at most two (possibly empty or
degenerate singleton) closed line segments. -/
def IsAtMostTwoSegments (S : Set E) : Prop :=
  ∃ A B : Set E, S = A ∪ B ∧ (A = ∅ ∨ ∃ a₁ a₂ : E, A = segment ℝ a₁ a₂) ∧
    (B = ∅ ∨ ∃ b₁ b₂ : E, B = segment ℝ b₁ b₂)

lemma isAtMostTwoSegments_def (S : Set E) :
    IsAtMostTwoSegments S = (∃ A B : Set E, S = A ∪ B ∧
      (A = ∅ ∨ ∃ a₁ a₂ : E, A = segment ℝ a₁ a₂) ∧
      (B = ∅ ∨ ∃ b₁ b₂ : E, B = segment ℝ b₁ b₂)) := rfl

@[simp, grind =] lemma isAtMostTwoSegments_iff {S : Set E} :
    IsAtMostTwoSegments S ↔ ∃ A B : Set E, S = A ∪ B ∧
      (A = ∅ ∨ ∃ a₁ a₂ : E, A = segment ℝ a₁ a₂) ∧
      (B = ∅ ∨ ∃ b₁ b₂ : E, B = segment ℝ b₁ b₂) := Iff.rfl

/-- Equivalence between `Convex.IsAtMostTwoSegments` and a union of two sets each empty, a
singleton, or a proper closed line segment. -/
lemma isAtMostTwoSegments_iff_pointOrProperSegment {S : Set E} :
    IsAtMostTwoSegments S ↔ ∃ A B : Set E, S = A ∪ B ∧
      (A = ∅ ∨ IsPointOrProperSegment A) ∧ (B = ∅ ∨ IsPointOrProperSegment B) := by
  simp only [isAtMostTwoSegments_iff, isPointOrProperSegment_iff_exists_segment]

lemma IsAtMostTwoSegments.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) {S : Set E} (hS : IsAtMostTwoSegments S) : IsAtMostTwoSegments (e '' S) := by
  rw [isAtMostTwoSegments_iff_pointOrProperSegment] at hS ⊢
  rcases hS with ⟨A, B, rfl, hA, hB⟩
  exact ⟨e '' A, e '' B, image_union e A B,
    hA.imp (fun h ↦ by simp [h]) (·.image_affineEquiv e),
    hB.imp (fun h ↦ by simp [h]) (·.image_affineEquiv e)⟩

/-- If $S$ is a union of at most two closed segments, $p \ne q$ both lie in $S$, and neither $p$
nor $q$ belongs to any proper closed segment contained in $S$, then $S = \{p, q\}$. -/
theorem IsAtMostTwoSegments.eq_pair_of_not_mem_proper_segment {S : Set E} {p q : E}
    (hS : IsAtMostTwoSegments S) (hpq : p ≠ q) (hp : p ∈ S) (hq : q ∈ S)
    (hp_seg : ∀ a b : E, a ≠ b → segment ℝ a b ⊆ S → p ∉ segment ℝ a b)
    (hq_seg : ∀ a b : E, a ≠ b → segment ℝ a b ⊆ S → q ∉ segment ℝ a b) : S = {p, q} := by
  have hsingle {A : Set E} {x : E} (hAS : A ⊆ S) (hA : A = ∅ ∨ ∃ a₁ a₂ : E, A = segment ℝ a₁ a₂)
      (hx_seg : ∀ a b : E, a ≠ b → segment ℝ a b ⊆ S → x ∉ segment ℝ a b) (hxA : x ∈ A) :
      A = {x} := by
    rcases hA with rfl | ⟨a₁, a₂, rfl⟩
    · exact hxA.elim
    · have : a₁ = a₂ := by_contra fun hne ↦ hx_seg a₁ a₂ hne hAS hxA
      subst this; rw [segment_same] at hxA ⊢; rw [mem_singleton_iff.mp hxA]
  have hgo {A B : Set E} (hAB : S = A ∪ B) (hA : A = ∅ ∨ ∃ a₁ a₂ : E, A = segment ℝ a₁ a₂)
      (hB : B = ∅ ∨ ∃ b₁ b₂ : E, B = segment ℝ b₁ b₂) (hpA : p ∈ A) : S = {p, q} := by
    have hAeq := hsingle (hAB.symm ▸ subset_union_left) hA hp_seg hpA
    have hqB : q ∈ B := (hAB ▸ hq : q ∈ A ∪ B).resolve_left (by simp [hAeq, hpq.symm])
    rw [hAB, hAeq, hsingle (hAB.symm ▸ subset_union_right) hB hq_seg hqB, singleton_union]
  rcases hS with ⟨A, B, hAB, hA, hB⟩
  exact (hAB ▸ hp : p ∈ A ∪ B).elim (hgo hAB hA hB) (hgo (hAB.trans (union_comm A B)) hB hA)

/-- Four-way topological and geometric classification of the intersection $S_1 \cap S_2$ of two
boundaries: disjoint, equal, one connected component (point, proper segment, or non-collinear vee),
or two disjoint connected components each a point or proper closed line segment. -/
inductive BoundaryInterOutcome [TopologicalSpace E] (S₁ S₂ : Set E) : Prop
  /-- Disjoint boundaries: $S_1 \cap S_2 = \emptyset$. -/
  | disjoint (h : S₁ ∩ S₂ = ∅) : BoundaryInterOutcome S₁ S₂
  /-- Equal boundaries: $S_1 = S_2$. -/
  | eq (h : S₁ = S₂) : BoundaryInterOutcome S₁ S₂
  /-- One connected component: point, proper closed segment, or non-collinear vee. -/
  | oneComp (hconn : IsConnected (S₁ ∩ S₂))
      (hcard : Nat.card (ConnectedComponents ↥(S₁ ∩ S₂)) = 1)
      (hshape : IsPointOrProperSegment (S₁ ∩ S₂) ∨ IsNoncollinearVee (S₁ ∩ S₂)) :
      BoundaryInterOutcome S₁ S₂
  /-- Two disjoint connected components $K_1, K_2$, each a point or proper closed segment. -/
  | twoComps (K₁ K₂ : Set E) (hdisj : Disjoint K₁ K₂)
      (hK₁ : IsPointOrProperSegment K₁) (hK₂ : IsPointOrProperSegment K₂)
      (hunion : S₁ ∩ S₂ = K₁ ∪ K₂) (hcard : Nat.card (ConnectedComponents ↥(S₁ ∩ S₂)) = 2)
      (hcomp₁ : ∀ x ∈ K₁, connectedComponentIn (S₁ ∩ S₂) x = K₁)
      (hcomp₂ : ∀ x ∈ K₂, connectedComponentIn (S₁ ∩ S₂) x = K₂) :
      BoundaryInterOutcome S₁ S₂

@[simp, grind =] lemma boundaryInterOutcome_iff [TopologicalSpace E] {S₁ S₂ : Set E} :
    BoundaryInterOutcome S₁ S₂ ↔
      S₁ ∩ S₂ = ∅ ∨ S₁ = S₂ ∨
      (IsConnected (S₁ ∩ S₂) ∧ Nat.card (ConnectedComponents ↥(S₁ ∩ S₂)) = 1 ∧
        (IsPointOrProperSegment (S₁ ∩ S₂) ∨ IsNoncollinearVee (S₁ ∩ S₂))) ∨
      ∃ K₁ K₂ : Set E, Disjoint K₁ K₂ ∧ IsPointOrProperSegment K₁ ∧ IsPointOrProperSegment K₂ ∧
        S₁ ∩ S₂ = K₁ ∪ K₂ ∧ Nat.card (ConnectedComponents ↥(S₁ ∩ S₂)) = 2 ∧
        (∀ x ∈ K₁, connectedComponentIn (S₁ ∩ S₂) x = K₁) ∧
        (∀ x ∈ K₂, connectedComponentIn (S₁ ∩ S₂) x = K₂) :=
  ⟨fun | .disjoint h => .inl h | .eq h => .inr (.inl h)
       | .oneComp hc hn hs => .inr (.inr (.inl ⟨hc, hn, hs⟩))
       | .twoComps K₁ K₂ hd h₁ h₂ hu hn c₁ c₂ =>
           .inr (.inr (.inr ⟨K₁, K₂, hd, h₁, h₂, hu, hn, c₁, c₂⟩)),
   fun | .inl h => .disjoint h | .inr (.inl h) => .eq h
       | .inr (.inr (.inl ⟨hc, hn, hs⟩)) => .oneComp hc hn hs
       | .inr (.inr (.inr ⟨K₁, K₂, hd, h₁, h₂, hu, hn, c₁, c₂⟩)) =>
           .twoComps K₁ K₂ hd h₁ h₂ hu hn c₁ c₂⟩

/-- When $S_1 \ne S_2$, `Convex.BoundaryInterOutcome S₁ S₂` implies
`Convex.IsAtMostTwoSegments (S₁ ∩ S₂)`. -/
theorem BoundaryInterOutcome.isAtMostTwoSegments_of_ne [TopologicalSpace E] {S₁ S₂ : Set E}
    (h : BoundaryInterOutcome S₁ S₂) (hne : S₁ ≠ S₂) : IsAtMostTwoSegments (S₁ ∩ S₂) := by
  rw [isAtMostTwoSegments_iff_pointOrProperSegment]
  rcases h with hemp | heq | ⟨_, _, hshape⟩ | ⟨K₁, K₂, _, hK₁, hK₂, hu, _, _, _⟩
  · exact ⟨∅, ∅, by simp [hemp], .inl rfl, .inl rfl⟩
  · exact (hne heq).elim
  · rcases hshape with hseg | ⟨p, a, b, hap, hbp, _, hvee⟩
    · exact ⟨S₁ ∩ S₂, ∅, by simp, .inr hseg, .inl rfl⟩
    · exact ⟨segment ℝ p a, segment ℝ p b, hvee,
        .inr (.inr ⟨p, a, hap.symm, rfl⟩), .inr (.inr ⟨p, b, hbp.symm, rfl⟩)⟩
  · exact ⟨K₁, K₂, hu, .inr hK₁, .inr hK₂⟩

/-- Explicit disjunctive classification of `S₁ ∩ S₂` when `BoundaryInterOutcome S₁ S₂` holds and
`S₁ ≠ S₂`: empty, singleton, pair of distinct points, single proper closed segment, proper closed
segment plus a disjoint point, two disjoint proper closed segments, or a non-collinear vee. -/
theorem BoundaryInterOutcome.exists_shape_of_ne [TopologicalSpace E] {S₁ S₂ : Set E}
    (h : BoundaryInterOutcome S₁ S₂) (hne : S₁ ≠ S₂) :
    S₁ ∩ S₂ = ∅ ∨ (∃ p : E, S₁ ∩ S₂ = {p}) ∨ (∃ p q : E, p ≠ q ∧ S₁ ∩ S₂ = {p, q}) ∨
    (∃ a b : E, a ≠ b ∧ S₁ ∩ S₂ = segment ℝ a b) ∨
    (∃ p a b : E, a ≠ b ∧ p ∉ segment ℝ a b ∧ S₁ ∩ S₂ = segment ℝ a b ∪ {p}) ∨
    (∃ a₁ a₂ b₁ b₂ : E, a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ Disjoint (segment ℝ a₁ a₂) (segment ℝ b₁ b₂) ∧
      S₁ ∩ S₂ = segment ℝ a₁ a₂ ∪ segment ℝ b₁ b₂) ∨
    IsNoncollinearVee (S₁ ∩ S₂) := by
  rcases h with hemp | heq | ⟨_, _, (⟨p, hp⟩ | ⟨a, b, hab, hs⟩) | hv⟩ |
    ⟨K₁, K₂, hd, h₁, h₂, hu, _, _, _⟩
  · exact .inl hemp
  · exact (hne heq).elim
  · exact .inr (.inl ⟨p, hp⟩)
  · exact .inr (.inr (.inr (.inl ⟨a, b, hab, hs⟩)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hv)))))
  · rcases h₁ with ⟨p, rfl⟩ | ⟨a₁, a₂, ha, rfl⟩ <;> rcases h₂ with ⟨q, rfl⟩ | ⟨b₁, b₂, hb, rfl⟩
    · exact .inr (.inr (.inl ⟨p, q, fun h ↦ hd.le_bot ⟨mem_singleton p, h ▸ mem_singleton q⟩,
        by rw [hu, singleton_union]⟩))
    · exact .inr (.inr (.inr (.inr (.inl ⟨p, b₁, b₂, hb,
        fun hp ↦ hd.le_bot ⟨mem_singleton p, hp⟩, by rw [hu, union_comm]⟩))))
    · exact .inr (.inr (.inr (.inr (.inl ⟨q, a₁, a₂, ha,
        fun hq ↦ hd.le_bot ⟨hq, mem_singleton q⟩, hu⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a₁, a₂, b₁, b₂, ha, hb, hd, hu⟩)))))

lemma IsNoncollinearVee.isConnected [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {K : Set E} (hK : IsNoncollinearVee K) : IsConnected K :=
  let ⟨p, a, b, _, _, _, h⟩ := hK
  h ▸ IsConnected.union ⟨p, left_mem_segment ℝ p a, left_mem_segment ℝ p b⟩
    ((convex_segment p a).isConnected ⟨p, left_mem_segment ℝ p a⟩)
    ((convex_segment p b).isConnected ⟨p, left_mem_segment ℝ p b⟩)

private lemma collinear_image_affineEquiv_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) (p a b : E) :
    Collinear ℝ ({e p, e a, e b} : Set F) ↔ Collinear ℝ ({p, a, b} : Set E) := by
  rw [collinear_iff_of_mem (mem_insert (e p) _), collinear_iff_of_mem (mem_insert p _)]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨e.linear.symm w, fun q hq ↦ ?_⟩,
    fun ⟨v, hv⟩ ↦ ⟨e.linear v, fun q hq ↦ ?_⟩⟩
  · obtain ⟨r, hr⟩ := hw (e q) (by rcases hq with rfl | rfl | rfl <;> simp)
    exact ⟨r, e.injective (by rw [e.map_vadd, map_smul, LinearEquiv.apply_symm_apply]; exact hr)⟩
  · obtain ⟨r, hr⟩ := hv (e.symm q) (by rcases hq with rfl | rfl | rfl <;> simp)
    exact ⟨r, by have h := congrArg e hr; rwa [e.map_vadd, map_smul, e.apply_symm_apply] at h⟩

lemma IsNoncollinearVee.image_affineEquiv {F : Type*} [AddCommGroup F] [Module ℝ F]
    (e : E ≃ᵃ[ℝ] F) {K : Set E} (hK : IsNoncollinearVee K) : IsNoncollinearVee (e '' K) :=
  let ⟨p, a, b, hap, hbp, hcol, h⟩ := hK
  ⟨e p, e a, e b, e.injective.ne hap, e.injective.ne hbp,
    fun hc ↦ hcol ((collinear_image_affineEquiv_iff e p a b).mp hc),
    (congrArg (e '' ·) h).trans <| (image_union e _ _).trans <|
      congrArg₂ (· ∪ ·) (image_segment ℝ e.toAffineMap p a) (image_segment ℝ e.toAffineMap p b)⟩

lemma BoundaryInterOutcome.of_pointOrProperSegment [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {S₁ S₂ : Set E} (h : IsPointOrProperSegment (S₁ ∩ S₂)) :
    BoundaryInterOutcome S₁ S₂ :=
  .oneComp h.isConnected (natCard_connectedComponents_of_isConnected h.isConnected) (.inl h)

lemma BoundaryInterOutcome.of_noncollinearVee [TopologicalSpace E] [ContinuousAdd E]
    [ContinuousSMul ℝ E] {S₁ S₂ : Set E} (h : IsNoncollinearVee (S₁ ∩ S₂)) :
    BoundaryInterOutcome S₁ S₂ :=
  .oneComp h.isConnected (natCard_connectedComponents_of_isConnected h.isConnected) (.inr h)

lemma BoundaryInterOutcome.of_twoPointOrProperSegments [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S₁ S₂ K₁ K₂ : Set E} (hdisj : Disjoint K₁ K₂)
    (hK₁ : IsPointOrProperSegment K₁) (hK₂ : IsPointOrProperSegment K₂)
    (hunion : S₁ ∩ S₂ = K₁ ∪ K₂) : BoundaryInterOutcome S₁ S₂ :=
  .twoComps K₁ K₂ hdisj hK₁ hK₂ hunion
    (hunion ▸ natCard_connectedComponents_union_eq_two hdisj hK₁.isClosed hK₂.isClosed
      hK₁.isConnected hK₂.isConnected)
    (fun _ hx ↦ hunion ▸ connectedComponentIn_union_left hdisj hK₁.isClosed hK₂.isClosed
      hK₁.isConnected hx)
    (fun _ hx ↦ hunion ▸ union_comm K₁ K₂ ▸ connectedComponentIn_union_left hdisj.symm hK₂.isClosed
      hK₁.isClosed hK₂.isConnected hx)

private lemma boundaryInterOutcome_of_two_empty_or_seg [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {S₁ S₂ K₁ K₂ : Set E} (hdisj : Disjoint K₁ K₂)
    (hunion : S₁ ∩ S₂ = K₁ ∪ K₂) (hK₁ : K₁ = ∅ ∨ IsPointOrProperSegment K₁)
    (hK₂ : K₂ = ∅ ∨ IsPointOrProperSegment K₂) : BoundaryInterOutcome S₁ S₂ := by
  rcases hK₁ with rfl | h₁ <;> rcases hK₂ with rfl | h₂
  · exact .disjoint (by simp [hunion])
  · exact .of_pointOrProperSegment (by simpa [hunion] using h₂)
  · exact .of_pointOrProperSegment (by simpa [hunion] using h₁)
  · exact .of_twoPointOrProperSegments hdisj h₁ h₂ hunion

lemma BoundaryInterOutcome.image_affineEquiv {F : Type*} [TopologicalSpace E] [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [T2Space F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    (e : E ≃ᵃ[ℝ] F) {S₁ S₂ : Set E} (h : BoundaryInterOutcome S₁ S₂) :
    BoundaryInterOutcome (e '' S₁) (e '' S₂) := by
  have hinter : e '' S₁ ∩ e '' S₂ = e '' (S₁ ∩ S₂) := (image_inter e.injective).symm
  rcases h with hdisj | heq | ⟨_, _, hp | hv⟩ | ⟨K₁, K₂, hd, h₁, h₂, hu, _, _, _⟩
  · exact .disjoint (by rw [hinter, hdisj, image_empty])
  · exact .eq (congrArg (e '' ·) heq)
  · exact .of_pointOrProperSegment (hinter ▸ hp.image_affineEquiv e)
  · exact .of_noncollinearVee (hinter ▸ hv.image_affineEquiv e)
  · exact .of_twoPointOrProperSegments
      (disjoint_iff_inter_eq_empty.mpr
        (by rw [← image_inter e.injective, hd.inter_eq, image_empty]))
      (h₁.image_affineEquiv e) (h₂.image_affineEquiv e) (by rw [hinter, hu, image_union])

end ClassificationPredicates

/-! ### 2. Different-scale (`c > 0, c ≠ 1`) homothetic case on `ℝ × ℝ` -/

section PlanarScaling

private lemma mem_interior_of_pos_smul_pair {D₁ : Set (ℝ × ℝ)} (hD₁_conv : Convex ℝ D₁)
    {u v s : ℝ} (hu_pos : 0 < u) (huv : u < v) (hs_pos : 0 < s) {q : ℝ × ℝ}
    (hu : u • q ∈ interior D₁) (hv : v • q ∈ interior D₁)
    (hs₁ : s • q ∈ D₁) (hs₂ : ((u / v) * s) • q ∈ D₁) :
    s • q ∈ interior D₁ ∨ ((u / v) * s) • q ∈ interior D₁ := by
  have hv_pos : 0 < v := hu_pos.trans huv
  have h_uv_lt : (u / v) * s < s := mul_lt_of_lt_one_left hs_pos ((div_lt_one hv_pos).mpr huv)
  rcases lt_trichotomy s v with hsv | rfl | hvs
  · exact .inl <| by simpa using (line_mem_interior_of_between hD₁_conv (p := (0 : ℝ × ℝ))
      (by simpa using hv) (by simpa using hs₂) (.inr ⟨h_uv_lt, hsv⟩))
  · exact .inl hv
  · have hu_lt : u < (u / v) * s := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hv_pos]; exact mul_lt_mul_of_pos_left hvs hu_pos
    exact .inr <| by simpa using (line_mem_interior_of_between hD₁_conv (p := (0 : ℝ × ℝ))
      (by simpa using hu) (by simpa using hs₁) (.inl ⟨hu_lt, h_uv_lt⟩))

private lemma exists_pos_smul_mem_interior_both {D₁ : Set (ℝ × ℝ)} (hD₁_conv : Convex ℝ D₁)
    {a b : ℝ} (ha_pos : 0 < a) (hb_pos : 0 < b) {p : ℝ × ℝ}
    (ha : a • p ∈ interior D₁) (hb : b • p ∈ D₁) :
    ∃ s : ℝ, 0 < s ∧ (s * a) • p ∈ interior D₁ ∧ (s * b) • p ∈ interior D₁ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_interior.preimage (by fun_prop : Continuous fun t : ℝ ↦ t • p)).mem_nhds ha)
  have hfrom {a' : ℝ} (ha'_pos : 0 < a') (ha' : a' • p ∈ interior D₁)
      (hord : (a' < a ∧ a < b) ∨ (b < a ∧ a < a')) :
      ∃ s : ℝ, 0 < s ∧ (s * a) • p ∈ interior D₁ ∧ (s * b) • p ∈ interior D₁ := by
    let s : ℝ := (a' / a + 1) / 2
    have hsa : s * a = (a' + a) / 2 := by dsimp [s]; field_simp [ha_pos.ne']
    have hmem (t : ℝ) (ht : (a' < t ∧ t < b) ∨ (b < t ∧ t < a')) : t • p ∈ interior D₁ := by
      simpa using line_mem_interior_of_between hD₁_conv (p := (0 : ℝ × ℝ))
        (by simpa using ha') (by simpa using hb) ht
    exact ⟨s, by dsimp [s]; positivity,
      hmem _ (hord.imp (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩)
        (fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩)),
      hmem _ (hord.imp (fun ⟨h1, _⟩ ↦ by
        have : s < 1 := by dsimp [s]; linarith [(div_lt_one ha_pos).mpr h1]
        exact ⟨by nlinarith, by nlinarith⟩) (fun ⟨_, h2⟩ ↦ by
        have : 1 < s := by dsimp [s]; linarith [(one_lt_div ha_pos).mpr h2]
        exact ⟨by nlinarith, by nlinarith⟩))⟩
  rcases lt_trichotomy a b with hab | rfl | hba
  · let δ : ℝ := min (ε / 2) (a / 2); have hδ : 0 < δ := lt_min (half_pos hε) (half_pos ha_pos)
    exact hfrom (a' := a - δ) (by linarith [min_le_right (ε / 2) (a / 2)]) (hball <| by
      rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)) (.inl ⟨by linarith, hab⟩)
  · exact ⟨1, one_pos, by simpa using ha, by simpa using ha⟩
  · exact hfrom (a' := a + ε / 2) (by linarith) (hball <| by
      rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε) (.inr ⟨hba, by linarith⟩)

private lemma mem_frontier_inter_iff_forall_pos_smul_notMem {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_conv : Convex ℝ D₁) {c : ℝ} (hc : 0 < c) (hc_ne : c ≠ 1)
    (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ c • x) '' D₁) {p : ℝ × ℝ} (hp : p ∈ D₁ ∩ D₂) :
    p ∈ frontier D₁ ∩ frontier D₂ ↔ ∀ t : ℝ, 0 < t → t • p ∉ interior D₁ ∩ interior D₂ := by
  let φ := positiveHomothetyHomeomorph c hc (0 : ℝ × ℝ)
  have hD₂_φ : D₂ = φ '' D₁ := by rw [hD₂]; exact image_congr fun x _ ↦ by simp [φ]
  have hint₂ (z : ℝ × ℝ) : z ∈ interior D₂ ↔ c⁻¹ • z ∈ interior D₁ := by
    rw [hD₂_φ, ← φ.image_interior]
    exact ⟨by rintro ⟨x, hx, rfl⟩; simpa [φ, hc.ne'] using hx,
      fun hz ↦ ⟨c⁻¹ • z, hz, by simp [φ, hc.ne']⟩⟩
  have hp₂' : c⁻¹ • p ∈ D₁ := by rcases hD₂ ▸ hp.2 with ⟨x, hx, rfl⟩; simpa [hc.ne'] using hx
  refine ⟨fun ⟨⟨_, hnot₁⟩, ⟨_, hnot₂⟩⟩ t ht ⟨ht₁, ht₂⟩ ↦ ?_,
    fun h_no ↦ ⟨⟨subset_closure hp.1, fun hp₁ ↦ ?_⟩, ⟨subset_closure hp.2, fun hp₂ ↦ ?_⟩⟩⟩
  · let q : ℝ × ℝ := t • p
    have hq₁ : (1 : ℝ) • q ∈ interior D₁ := by simpa [q] using ht₁
    have hq₂ : c⁻¹ • q ∈ interior D₁ := (hint₂ (t • p)).mp ht₂
    have hq_inv : (c⁻¹ * t⁻¹) • q = c⁻¹ • p := by
      dsimp [q]; rw [smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have hsc : (1 / c⁻¹) * (c⁻¹ * t⁻¹) = t⁻¹ := by field_simp [hc.ne']
      exact (mem_interior_of_pos_smul_pair hD₁_conv one_pos ((one_lt_inv₀ hc).mpr hlt)
        (mul_pos (inv_pos.mpr hc) (inv_pos.mpr ht)) hq₁ hq₂ (hq_inv ▸ hp₂')
        (hsc.symm ▸ (by simpa [q, ht.ne'] using hp.1))).elim
        (fun h₂ ↦ hnot₂ ((hint₂ p).mpr (hq_inv ▸ h₂)))
        (fun h₁ ↦ hnot₁ (by rwa [hsc, show t⁻¹ • q = p from inv_smul_smul₀ ht.ne' p] at h₁))
    · exact (mem_interior_of_pos_smul_pair hD₁_conv (inv_pos.mpr hc) (inv_lt_one_of_one_lt₀ hgt)
        (inv_pos.mpr ht) hq₂ hq₁ (by simpa [q, ht.ne'] using hp.1)
        (by rw [div_one]; exact hq_inv ▸ hp₂')).elim
        (fun h₁ ↦ hnot₁ (inv_smul_smul₀ ht.ne' p ▸ h₁))
        (fun h₂ ↦ hnot₂ ((hint₂ p).mpr (hq_inv ▸ (by rwa [div_one] at h₂))))
  · obtain ⟨s, hs, h₁, h₂⟩ := exists_pos_smul_mem_interior_both hD₁_conv
      one_pos (inv_pos.mpr hc) (by simpa using hp₁) hp₂'
    exact h_no s hs ⟨by simpa using h₁, (hint₂ _).mpr (by simpa [smul_smul, mul_comm] using h₂)⟩
  · obtain ⟨s, hs, h₁, h₂⟩ := exists_pos_smul_mem_interior_both hD₁_conv
      (inv_pos.mpr hc) one_pos ((hint₂ p).mp hp₂) (by simpa using hp.1)
    exact h_no s hs ⟨by simpa using h₂, (hint₂ _).mpr (by simpa [smul_smul, mul_comm] using h₁)⟩

private def raySlopes (U : Set (ℝ × ℝ)) : Set ℝ :=
  {m : ℝ | ∃ t : ℝ, 0 < t ∧ (t, t * m) ∈ U}

private lemma raySlopes_spec {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (h0_not_U : ((0 : ℝ), (0 : ℝ)) ∉ U) (h01 : ((0 : ℝ), (1 : ℝ)) ∈ U)
    (hU_nonneg : ∀ p ∈ U, 0 ≤ p.2) :
    0 ≤ sInf (raySlopes U) ∧
      ∀ p ∈ closure U, 0 ≤ p.1 →
        ((∀ t : ℝ, 0 < t → t • p ∉ U) ↔ p.2 = sInf (raySlopes U) * p.1) := by
  let m₀ : ℝ := sInf (raySlopes U)
  have h_lb : ∀ m ∈ raySlopes U, 0 ≤ m :=
    fun _ ⟨_, ht, htm⟩ ↦ nonneg_of_mul_nonneg_right (hU_nonneg _ htm) ht
  have h_ne : (raySlopes U).Nonempty := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      ((hU_open.preimage (by fun_prop : Continuous fun t : ℝ ↦ (t, (1 : ℝ)))).mem_nhds h01)
    exact ⟨(ε / 2)⁻¹, ε / 2, half_pos hε, by
      rw [mul_inv_cancel₀ (half_pos hε).ne']
      exact hball (by
        rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε)⟩
  have hm₀ : 0 ≤ m₀ := le_csInf h_ne h_lb
  have h_eq : raySlopes U = Ioi m₀ := by
    refine Subset.antisymm (fun m ⟨t, ht, htm⟩ ↦ ?_) (fun m hm ↦ ?_)
    · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
        ((hU_open.preimage (by fun_prop : Continuous fun s : ℝ ↦ (t, t * s))).mem_nhds htm)
      exact lt_of_le_of_lt (csInf_le ⟨0, h_lb⟩ ⟨t, ht, hball (by
        rw [mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
        exact half_lt_self hε)⟩) (by linarith)
    · have ⟨m₁, ⟨t₁, ht₁, htm₁⟩, hm₁_lt⟩ : ∃ m₁ ∈ raySlopes U, m₁ < m := by
        by_contra! h; exact hm.out.not_ge (le_csInf h_ne h)
      have hden : 0 < 1 + (m - m₁) * t₁ := by nlinarith
      let a : ℝ := 1 / (1 + (m - m₁) * t₁); let b : ℝ := ((m - m₁) * t₁) / (1 + (m - m₁) * t₁)
      have hcomb : (a * t₁, (a * t₁) * m) = a • (t₁, t₁ * m₁) + b • ((0 : ℝ), (1 : ℝ)) :=
        Prod.ext (by dsimp; ring) (by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, a, b]
          field_simp [hden.ne']; ring)
      exact ⟨a * t₁, mul_pos (div_pos one_pos hden) ht₁, hcomb ▸
        hU_conv htm₁ h01 (div_pos one_pos hden).le (div_pos (mul_pos (by linarith) ht₁) hden).le
          (by dsimp [a, b]; rw [← add_div, div_eq_iff hden.ne']; ring)⟩
  have hbound : ∀ p ∈ closure U, m₀ * p.1 ≤ p.2 :=
    (isClosed_le (continuous_const.mul continuous_fst) continuous_snd).closure_subset_iff.mpr
      fun p hp ↦ (lt_or_ge 0 p.1).elim
        (fun hp1 ↦ have hm : p.2 / p.1 ∈ Ioi m₀ :=
            h_eq ▸ ⟨p.1, hp1, by simpa [mul_div_cancel₀ _ hp1.ne'] using hp⟩
          ((lt_div_iff₀ hp1).mp hm).le)
        (fun hp1 ↦ (mul_nonpos_of_nonneg_of_nonpos hm₀ hp1).trans (hU_nonneg p hp))
  refine ⟨hm₀, fun p hp_cl hp1 ↦ ⟨fun h_no ↦ ?_, fun hp2 t ht htpU ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hp1 with hp1_zero | hp1_pos
    · have hp1_eq : p.1 = 0 := hp1_zero.symm; rw [hp1_eq, mul_zero]
      exact (eq_or_lt_of_le (by simpa [hp1_eq] using hbound p hp_cl : 0 ≤ p.2)).elim Eq.symm
        fun h2 ↦ (h_no p.2⁻¹ (inv_pos.mpr h2)
          ((Prod.ext (by simp [hp1_eq]) (inv_mul_cancel₀ h2.ne') : p.2⁻¹ • p = (0, 1)).symm ▸
            h01)).elim
    · refine le_antisymm ?_ (hbound p hp_cl); by_contra! hlt
      obtain ⟨t, ht, htm⟩ := show p.2 / p.1 ∈ raySlopes U by
        rw [h_eq, mem_Ioi, lt_div_iff₀ hp1_pos]; exact hlt
      exact h_no (t / p.1) (div_pos ht hp1_pos)
        ((Prod.ext (div_mul_cancel₀ t hp1_pos.ne') (by dsimp; ring) :
          (t / p.1) • p = (t, t * (p.2 / p.1))).symm ▸ htm)
  · rcases eq_or_lt_of_le hp1 with hp1_zero | hp1_pos
    · have hp0 : p = 0 := Prod.ext hp1_zero.symm (by rw [hp2, ← hp1_zero, mul_zero]; rfl)
      rw [hp0, smul_zero] at htpU; exact h0_not_U htpU
    · have hm_in : m₀ ∈ raySlopes U := ⟨t * p.1, mul_pos ht hp1_pos,
        (Prod.ext rfl (by dsimp; rw [hp2]; ring) : (t * p.1, t * p.1 * m₀) = t • p).symm ▸ htpU⟩
      rw [h_eq] at hm_in; exact hm_in.out.ne rfl

private lemma ray_subset_empty_or_seg {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (m : ℝ) :
    {p : ℝ × ℝ | p ∈ K ∧ 0 ≤ p.1 ∧ p.2 = m * p.1} = ∅ ∨
      IsPointOrProperSegment {p : ℝ × ℝ | p ∈ K ∧ 0 ≤ p.1 ∧ p.2 = m * p.1} :=
  compact_convex_subset_line_eq_empty_or_isPointOrProperSegment
    (hK_comp.inter_right ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq continuous_snd (continuous_const.mul continuous_fst))))
    (fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ⟨hK_conv hp₁.1 hp₂.1 ha hb hab,
      add_nonneg (mul_nonneg ha hp₁.2.1) (mul_nonneg hb hp₂.2.1), by
        simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          hp₁.2.2, hp₂.2.2]; ring⟩)
    (0, 0) (1, m) fun p hp ↦ ⟨p.1, Prod.ext (by simp) (by simp [hp.2.2, mul_comm])⟩

private lemma ray_inter_eq_segment_zero {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) (h0 : ((0 : ℝ), (0 : ℝ)) ∈ K) (m : ℝ) :
    ∃ a : ℝ, 0 ≤ a ∧
      {p : ℝ × ℝ | p ∈ K ∧ 0 ≤ p.1 ∧ p.2 = m * p.1} = segment ℝ (0, 0) (a, m * a) := by
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ K ∧ 0 ≤ p.1 ∧ p.2 = m * p.1}
  have h0R : ((0 : ℝ), (0 : ℝ)) ∈ R := ⟨h0, le_rfl, (mul_zero m).symm⟩
  have hR : R = ∅ ∨ IsPointOrProperSegment R := ray_subset_empty_or_seg hK_comp hK_conv m
  rcases hR with hemp | ⟨p, hp⟩ | ⟨p₁, p₂, _, hseg⟩
  · exact (hemp ▸ h0R).elim
  · have hp0 : p = (0, 0) := (mem_singleton_iff.mp (hp ▸ h0R)).symm
    exact ⟨0, le_rfl, by change R = _; rw [hp, hp0, mul_zero, segment_same]⟩
  · have hp₁R : p₁ ∈ R := hseg.symm ▸ left_mem_segment ℝ p₁ p₂
    have hp₂R : p₂ ∈ R := hseg.symm ▸ right_mem_segment ℝ p₁ p₂
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg ▸ h0R
    have hfst : a * p₁.1 + b * p₂.1 = 0 := congrArg Prod.fst hcomb
    rcases eq_or_lt_of_le hp₁R.2.1 with hp₁0 | hp₁_pos
    · have hp₁_eq : p₁ = (0, 0) := Prod.ext hp₁0.symm (by rw [hp₁R.2.2, ← hp₁0, mul_zero])
      exact ⟨p₂.1, hp₂R.2.1, by change R = _; rw [hseg, hp₁_eq, ← hp₂R.2.2]⟩
    · have hp₂0 : p₂.1 = 0 := by_contra fun hne ↦ by
        have : 0 < p₂.1 := lt_of_le_of_ne hp₂R.2.1 (Ne.symm hne)
        rcases eq_or_lt_of_le ha with rfl | _ <;> nlinarith
      have hp₂_eq : p₂ = (0, 0) := Prod.ext hp₂0 (by rw [hp₂R.2.2, hp₂0, mul_zero])
      exact ⟨p₁.1, hp₁R.2.1, by change R = _; rw [hseg, segment_symm, hp₂_eq, ← hp₁R.2.2]⟩

private lemma not_collinear_of_det_ne_zero {p a b : ℝ × ℝ}
    (hdet : (a - p).1 * (b - p).2 - (a - p).2 * (b - p).1 ≠ 0) :
    ¬ Collinear ℝ ({p, a, b} : Set (ℝ × ℝ)) := by
  rw [collinear_iff_of_mem (mem_insert p _)]; rintro ⟨v, hv⟩
  obtain ⟨r₁, hr₁⟩ := hv a (by simp); obtain ⟨r₂, hr₂⟩ := hv b (by simp)
  apply hdet; rw [sub_eq_iff_eq_add.mpr hr₁, sub_eq_iff_eq_add.mpr hr₂]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma boundaryInterOutcome_of_two_rays_zero {S₁ S₂ : Set (ℝ × ℝ)} {a b m₁ m₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (hunion : S₁ ∩ S₂ = segment ℝ (0, 0) (a, m₁ * a) ∪ segment ℝ (0, 0) (-b, m₂ * b)) :
    BoundaryInterOutcome S₁ S₂ := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hu : S₁ ∩ S₂ = segment ℝ (0, 0) (-b, m₂ * b) := by
      rw [hunion, mul_zero, segment_same,
        union_eq_self_of_subset_left (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · exact .of_pointOrProperSegment (.inl ⟨(0, 0), by simpa using hu⟩)
    · exact .of_pointOrProperSegment
        (.inr ⟨(0, 0), (-b, m₂ * b), fun h ↦ by linarith [congrArg Prod.fst h], hu⟩)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have hu : S₁ ∩ S₂ = segment ℝ (0, 0) (a, m₁ * a) := by
        rw [hunion, neg_zero, mul_zero, segment_same,
          union_eq_self_of_subset_right (singleton_subset_iff.mpr (left_mem_segment ℝ _ _))]
      exact .of_pointOrProperSegment
        (.inr ⟨(0, 0), (a, m₁ * a), fun h ↦ by linarith [congrArg Prod.fst h], hu⟩)
    · by_cases hm : m₁ = 0 ∧ m₂ = 0
      · rcases hm with ⟨rfl, rfl⟩
        let φ : ℝ →ᵃ[ℝ] (ℝ × ℝ) := AffineMap.lineMap (0, 0) (1, 0)
        have hφ (t : ℝ) : φ t = (t, 0) := by ext <;> simp [φ, AffineMap.lineMap_apply_module']
        have hu : S₁ ∩ S₂ = segment ℝ (-b, 0) (a, 0) := by
          rw [hunion, zero_mul, zero_mul, union_comm, segment_symm ℝ ((0 : ℝ), (0 : ℝ)) (-b, 0),
            ← hφ (-b), ← hφ 0, ← hφ a, ← image_segment ℝ φ (-b) 0, ← image_segment ℝ φ 0 a,
            ← image_union, segment_eq_Icc (by linarith), segment_eq_Icc ha_pos.le,
            Icc_union_Icc_eq_Icc (by linarith) ha_pos.le, ← segment_eq_Icc (by linarith),
            image_segment ℝ φ (-b) a]
        exact .of_pointOrProperSegment
          (.inr ⟨(-b, 0), (a, 0), fun h ↦ by linarith [congrArg Prod.fst h], hu⟩)
      · have hm_sum : 0 < m₁ + m₂ := by by_contra hle; exact hm ⟨by linarith, by linarith⟩
        refine .of_noncollinearVee ⟨(0, 0), (a, m₁ * a), (-b, m₂ * b),
          fun h ↦ by linarith [congrArg Prod.fst h], fun h ↦ by linarith [congrArg Prod.fst h],
          not_collinear_of_det_ne_zero (by
            simp only [Prod.fst_sub, Prod.snd_sub, sub_zero]
            rw [show a * (m₂ * b) - m₁ * a * -b = a * b * (m₁ + m₂) by ring]; positivity), hunion⟩

private noncomputable def reflectX : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
  linearEquivOfDetNeZero (-1, 0) (0, 1) (by norm_num)

private lemma reflectX_apply (p : ℝ × ℝ) : reflectX p = (-p.1, p.2) := by
  ext <;> simp [reflectX, linearEquivOfDetNeZero_apply]

private lemma reflectX_involutive (p : ℝ × ℝ) : reflectX (reflectX p) = p := by
  ext <;> simp [reflectX_apply]

private lemma boundaryInterOutcome_of_scale_halfPlane {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁)
    {c : ℝ} (hc : 0 < c) (hc_ne : c ≠ 1) (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ c • x) '' D₁)
    (h0_not_int : ((0 : ℝ), (0 : ℝ)) ∉ interior D₁)
    (h01_mem : ((0 : ℝ), (1 : ℝ)) ∈ interior D₁ ∩ interior D₂)
    (h_nonneg : ∀ p ∈ D₁ ∩ D₂, 0 ≤ p.2) :
    BoundaryInterOutcome (frontier D₁) (frontier D₂) := by
  have hD₂_comp : IsCompact D₂ := hD₂ ▸ hD₁_comp.image (by fun_prop)
  have hD₂_conv : Convex ℝ D₂ := hD₂ ▸ hD₁_conv.linear_image (LinearMap.lsmul ℝ (ℝ × ℝ) c)
  let U : Set (ℝ × ℝ) := interior D₁ ∩ interior D₂
  let href := homeomorphOfLinearEquivProd reflectX; let U' : Set (ℝ × ℝ) := reflectX '' U
  have hU_open : IsOpen U := isOpen_interior.inter isOpen_interior
  have hU_conv : Convex ℝ U := hD₁_conv.interior.inter hD₂_conv.interior
  have hU'_open : IsOpen U' := href.isOpenMap U hU_open
  have hcl_U : closure U = D₁ ∩ D₂ := closure_interior_inter_eq
    hD₁_comp.isClosed hD₂_comp.isClosed hD₁_conv hD₂_conv ⟨(0, 1), h01_mem⟩
  have hcl_U' : closure U' = reflectX '' (D₁ ∩ D₂) := by
    rw [show U' = href '' U from rfl, ← href.image_closure, hcl_U]; rfl
  have hU_nonneg : ∀ p ∈ U, 0 ≤ p.2 := fun p hp ↦
    h_nonneg p ⟨interior_subset hp.1, interior_subset hp.2⟩
  have h0_not_U' : ((0 : ℝ), (0 : ℝ)) ∉ U' := fun ⟨p, hp, hp0⟩ ↦
    h0_not_int (((by simpa [reflectX_apply] using congrArg reflectX hp0 : p = (0, 0)) ▸ hp).1)
  obtain ⟨hm₁, hspec₁⟩ := raySlopes_spec hU_open hU_conv (fun h ↦ h0_not_int h.1) h01_mem hU_nonneg
  obtain ⟨hm₂, hspec₂⟩ := raySlopes_spec hU'_open (hU_conv.linear_image reflectX.toLinearMap)
    h0_not_U' ⟨(0, 1), h01_mem, by simp [reflectX_apply]⟩
    (by rintro _ ⟨p, hp, rfl⟩; simpa [reflectX_apply] using hU_nonneg p hp)
  let m₁ : ℝ := sInf (raySlopes U); let m₂ : ℝ := sInf (raySlopes U')
  have href_no (p : ℝ × ℝ) : (∀ t : ℝ, 0 < t → t • p ∉ U) ↔
      (∀ t : ℝ, 0 < t → t • reflectX p ∉ U') :=
    ⟨fun h t ht ⟨q, hq, hq_eq⟩ ↦ by
        rw [← map_smul] at hq_eq; exact h t ht (reflectX.injective hq_eq ▸ hq),
      fun h t ht hpU ↦ h t ht ⟨t • p, hpU, map_smul reflectX t p⟩⟩
  let R₁ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ 0 ≤ p.1 ∧ p.2 = m₁ * p.1}
  let R₂ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p ∈ D₁ ∩ D₂ ∧ p.1 ≤ 0 ∧ p.2 = -m₂ * p.1}
  have hunion : frontier D₁ ∩ frontier D₂ = R₁ ∪ R₂ := by
    ext p; simp only [R₁, R₂, mem_union, mem_ofPred_eq]
    by_cases hp : p ∈ D₁ ∩ D₂
    · rw [mem_frontier_inter_iff_forall_pos_smul_notMem hD₁_conv hc hc_ne hD₂ hp]
      rcases le_total 0 p.1 with hp1 | hp1
      · have h1 := hspec₁ p (hcl_U.symm ▸ hp) hp1
        exact ⟨fun h ↦ .inl ⟨hp, hp1, h1.mp h⟩, fun h ↦ h.elim (fun ⟨_, _, h2⟩ ↦ h1.mpr h2)
          fun ⟨_, hp1', h2⟩ ↦ h1.mpr (by rw [h2, le_antisymm hp1' hp1, mul_zero, mul_zero])⟩
      · have h2 := (href_no p).trans
          (hspec₂ (reflectX p) (hcl_U'.symm ▸ ⟨p, hp, rfl⟩) (by simpa [reflectX_apply] using hp1))
        simp only [reflectX_apply, mul_neg, ← neg_mul] at h2
        exact ⟨fun h ↦ .inr ⟨hp, hp1, h2.mp h⟩, fun h ↦ h.elim
          (fun ⟨_, hp1', h3⟩ ↦ h2.mpr (by rw [h3, le_antisymm hp1 hp1', mul_zero, mul_zero]))
          fun ⟨_, _, h3⟩ ↦ h2.mpr h3⟩
    · exact ⟨fun h ↦ (hp ⟨hD₁_comp.isClosed.frontier_subset h.1,
        hD₂_comp.isClosed.frontier_subset h.2⟩).elim,
        by rintro (⟨h, _, _⟩ | ⟨h, _, _⟩) <;> exact (hp h).elim⟩
  let K' : Set (ℝ × ℝ) := reflectX '' (D₁ ∩ D₂)
  have hK'_comp : IsCompact K' := (hD₁_comp.inter hD₂_comp).image href.continuous
  have hK'_conv : Convex ℝ K' := (hD₁_conv.inter hD₂_conv).linear_image reflectX.toLinearMap
  have hR₂_img : R₂ = reflectX '' {q : ℝ × ℝ | q ∈ K' ∧ 0 ≤ q.1 ∧ q.2 = m₂ * q.1} := by
    ext p; simp only [R₂, K', mem_ofPred_eq, mem_image]
    refine ⟨fun ⟨hp, hp1, hp2⟩ ↦ ⟨reflectX p, ⟨⟨p, hp, rfl⟩, by simpa [reflectX_apply] using hp1,
      by simp [reflectX_apply, hp2]⟩, reflectX_involutive p⟩, ?_⟩
    rintro ⟨_, ⟨⟨p₀, hp₀, rfl⟩, hq1, hq2⟩, rfl⟩
    rw [reflectX_involutive]; simp only [reflectX_apply, Left.nonneg_neg_iff] at hq1 hq2
    exact ⟨hp₀, hq1, by linarith⟩
  by_cases h0_mem : ((0 : ℝ), (0 : ℝ)) ∈ D₁ ∩ D₂
  · obtain ⟨a, ha, hR₁_seg⟩ :=
      ray_inter_eq_segment_zero (hD₁_comp.inter hD₂_comp) (hD₁_conv.inter hD₂_conv) h0_mem m₁
    obtain ⟨b, hb, hR₂'_seg⟩ :=
      ray_inter_eq_segment_zero hK'_comp hK'_conv ⟨(0, 0), h0_mem, by simp [reflectX_apply]⟩ m₂
    have hR₂_seg : R₂ = segment ℝ (0, 0) (-b, m₂ * b) :=
      (hR₂_img.trans (congrArg (reflectX '' ·) hR₂'_seg)).trans <|
        (image_segment ℝ reflectX.toLinearMap.toAffineMap (0, 0) (b, m₂ * b)).trans
          (by congr 1 <;> ext <;> simp [reflectX_apply])
    exact boundaryInterOutcome_of_two_rays_zero ha hb hm₁ hm₂
      (hunion.trans (congrArg₂ (· ∪ ·) hR₁_seg hR₂_seg))
  · have hdisj : Disjoint R₁ R₂ := disjoint_iff_inter_eq_empty.mpr <| eq_empty_iff_forall_notMem.mpr
      fun p ⟨⟨hp_mem, hp1_ge, hp2⟩, ⟨_, hp1_le, _⟩⟩ ↦
        have hp1 : p.1 = 0 := le_antisymm hp1_le hp1_ge
        h0_mem ((Prod.ext hp1 (by rw [hp2, hp1, mul_zero]) : p = (0, 0)) ▸ hp_mem)
    exact boundaryInterOutcome_of_two_empty_or_seg hdisj hunion
      (ray_subset_empty_or_seg (hD₁_comp.inter hD₂_comp) (hD₁_conv.inter hD₂_conv) m₁)
      (hR₂_img.symm ▸ (ray_subset_empty_or_seg hK'_comp hK'_conv m₂).imp
        (fun h ↦ by simp [h]) (·.image_linearEquiv reflectX))

private lemma boundaryInterOutcome_of_scale {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁)
    {c : ℝ} (hc : 0 < c) (hc_ne : c ≠ 1) (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ c • x) '' D₁)
    (hU_ne : (interior D₁ ∩ interior D₂).Nonempty) :
    BoundaryInterOutcome (frontier D₁) (frontier D₂) := by
  let φ := positiveHomothetyHomeomorph c hc (0 : ℝ × ℝ)
  have hD₂_φ : D₂ = φ '' D₁ := by rw [hD₂]; exact image_congr fun x _ ↦ by simp [φ]
  have hD₂_comp : IsCompact D₂ := hD₂_φ ▸ hD₁_comp.image φ.continuous
  by_cases h0_int : ((0 : ℝ), (0 : ℝ)) ∈ interior D₁
  · refine .disjoint (eq_empty_iff_forall_notMem.mpr fun p hfront ↦ ?_)
    have hp : p ∈ D₁ ∩ D₂ :=
      ⟨hD₁_comp.isClosed.frontier_subset hfront.1, hD₂_comp.isClosed.frontier_subset hfront.2⟩
    have h0_pre : (0 : ℝ) ∈ (fun t : ℝ ↦ t • p) ⁻¹' (interior D₁ ∩ interior D₂) := by
      rw [mem_preimage, zero_smul]
      exact ⟨h0_int, hD₂_φ ▸ φ.image_interior D₁ ▸ ⟨(0, 0), h0_int, by simp [φ]⟩⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
      (((isOpen_interior.inter isOpen_interior).preimage (by fun_prop)).mem_nhds h0_pre)
    exact (mem_frontier_inter_iff_forall_pos_smul_notMem hD₁_conv hc hc_ne hD₂ hp).mp hfront
      (ε / 2) (half_pos hε) (hball (by
        rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε))
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hD₁_conv.interior isOpen_interior h0_int
    have hf_pos : ∀ z ∈ interior D₁, 0 < f z := fun z hz ↦ by
      simpa [Prod.mk_zero_zero] using hf z hz
    have hf_apply (z : ℝ × ℝ) : f z = z.1 * f (1, 0) + z.2 * f (0, 1) := by
      conv_lhs => rw [show z = z.1 • ((1 : ℝ), (0 : ℝ)) + z.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    obtain ⟨p₀, hp₀₁, hp₀₂⟩ := hU_ne; have hfp₀ : 0 < f p₀ := hf_pos p₀ hp₀₁
    have hf_nonneg : ∀ z ∈ D₁, 0 ≤ f z := by
      rw [← (hD₁_conv.closure_interior_eq_closure_of_nonempty_interior ⟨p₀, hp₀₁⟩).trans
        hD₁_comp.isClosed.closure_eq]
      exact (isClosed_le continuous_const f.continuous).closure_subset_iff.mpr
        fun z hz ↦ (hf_pos z hz).le
    let u : ℝ × ℝ := (-f (0, 1), f (1, 0))
    have hdet_eq : u.1 * p₀.2 - u.2 * p₀.1 = -f p₀ := by dsimp [u]; rw [hf_apply p₀]; ring
    let e := linearEquivOfDetNeZero u p₀ (by rw [hdet_eq]; linarith)
    let he := homeomorphOfLinearEquivProd e.symm
    have hD₂'_eq : he '' D₂ = (fun x : ℝ × ℝ ↦ c • x) '' (he '' D₁) := by
      rw [hD₂, ← image_comp, ← image_comp]
      exact image_congr fun x _ ↦ by simp [he, Function.comp_apply, map_smul]
    have hint₁ : interior (he '' D₁) = e.symm '' interior D₁ := (he.image_interior D₁).symm
    have h0_not_int' : ((0 : ℝ), (0 : ℝ)) ∉ interior (he '' D₁) := by
      rw [hint₁]; rintro ⟨z, hz, hz0⟩
      have hz0' : e.symm z = e.symm ((0 : ℝ), (0 : ℝ)) :=
        hz0.trans (by rw [Prod.mk_zero_zero, map_zero])
      exact h0_int (e.symm.injective hz0' ▸ hz)
    have hp₀_symm : e.symm p₀ = (0, 1) :=
      e.injective (by rw [e.apply_symm_apply]; ext <;> simp [e])
    have h_nonneg' : ∀ q ∈ he '' D₁ ∩ he '' D₂, 0 ≤ q.2 := by
      rintro _ ⟨⟨z, hz₁, rfl⟩, _⟩
      have hq2 : (he z).2 = f z / f p₀ := by
        simp only [he, homeomorphOfLinearEquivProd_apply, e, linearEquivOfDetNeZero_symm_apply,
          hdet_eq, u]
        rw [hf_apply z, div_eq_div_iff (neg_ne_zero.mpr hfp₀.ne') hfp₀.ne']; ring
      exact hq2 ▸ div_nonneg (hf_nonneg z hz₁) hfp₀.le
    have hout' := boundaryInterOutcome_of_scale_halfPlane (hD₁_comp.image he.continuous)
      (hD₁_conv.linear_image e.symm.toLinearMap) hc hc_ne hD₂'_eq h0_not_int'
      (by rw [hint₁, ← he.image_interior D₂, ← hp₀_symm]; exact ⟨⟨p₀, hp₀₁, rfl⟩, ⟨p₀, hp₀₂, rfl⟩⟩)
      h_nonneg'
    rw [(he.image_frontier D₁).symm, (he.image_frontier D₂).symm] at hout'
    have hout := hout'.image_affineEquiv e.toAffineEquiv
    have h_id (S : Set (ℝ × ℝ)) : e.toAffineEquiv '' (he '' S) = S := e.toEquiv.image_symm_image S
    rwa [h_id, h_id] at hout

end PlanarScaling

/-! ### 3. Schäffer's theorem for planar homotheties and spheres -/

section SchafferTheorem

/-- Schäffer's theorem on $\mathbb{R} \times \mathbb{R}$: for any compact convex subset
$D_1 \subseteq \mathbb{R} \times \mathbb{R}$, positive scaling factor $c > 0$, and translation
vector $v$, the boundaries $\partial D_1$ and $\partial(c D_1 + v)$ satisfy
`Convex.BoundaryInterOutcome`. -/
theorem boundaryInterOutcome_frontier_homothety_prod {D₁ D₂ : Set (ℝ × ℝ)}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁) {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ)
    (hD₂ : D₂ = (fun x : ℝ × ℝ ↦ c • x + v) '' D₁) :
    BoundaryInterOutcome (frontier D₁) (frontier D₂) := by
  rcases (interior D₁ ∩ interior D₂).eq_empty_or_nonempty with hdisj | hU_ne
  · exact (frontier_inter_eq_empty_or_seg_of_interior_inter_eq_empty hD₁_comp hD₁_conv hc v hD₂
      hdisj).elim .disjoint .of_pointOrProperSegment
  · by_cases hc1 : c = 1
    · subst hc1; by_cases hv : v = 0
      · exact .eq (by rw [hD₂, hv]; simp)
      · obtain ⟨K₁, K₂, hd, hu, h₁, h₂⟩ :=
          frontier_inter_translate_prod_eq_union_two_disjoint hD₁_comp hD₁_conv hv hD₂
        exact boundaryInterOutcome_of_two_empty_or_seg hd hu h₁ h₂
    · let z : ℝ × ℝ := (1 - c)⁻¹ • v
      have hzv : -z + v = -(c • z) := by
        have hsc : -(1 - c)⁻¹ + 1 = -(c * (1 - c)⁻¹) := by
          field_simp [sub_ne_zero.mpr (Ne.symm hc1)]; ring
        calc -((1 - c)⁻¹ • v) + v = (-(1 - c)⁻¹ + 1) • v := by module
          _ = -(c • (1 - c)⁻¹ • v) := by rw [hsc, neg_smul, mul_smul]
      have hD₂'_eq : (-z) +ᵥ D₂ = (fun x : ℝ × ℝ ↦ c • x) '' ((-z) +ᵥ D₁) := by
        ext q; simp only [hD₂, mem_vadd_set, mem_image, vadd_eq_add]
        exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
                  exact ⟨-z + x, ⟨x, hx, rfl⟩, by rw [smul_add, smul_neg, ← hzv]; abel⟩,
          by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
             exact ⟨c • x + v, ⟨x, hx, rfl⟩, by rw [smul_add, smul_neg, ← hzv]; abel⟩⟩
      let hz_h := Homeomorph.addLeft (-z)
      have hz_vadd (S : Set (ℝ × ℝ)) : (-z) +ᵥ S = hz_h '' S := rfl
      have hout' := boundaryInterOutcome_of_scale
        (hz_vadd D₁ ▸ hD₁_comp.image hz_h.continuous) (hD₁_conv.vadd (-z)) hc hc1 hD₂'_eq
        (by rw [hz_vadd D₁, hz_vadd D₂, ← hz_h.image_interior, ← hz_h.image_interior,
          ← hz_vadd, ← hz_vadd, ← vadd_set_inter]; exact hU_ne.vadd_set)
      rw [hz_vadd D₁, hz_vadd D₂, ← hz_h.image_frontier, ← hz_h.image_frontier,
        ← hz_vadd, ← hz_vadd] at hout'
      have hout := hout'.image_affineEquiv (AffineEquiv.constVAdd ℝ (ℝ × ℝ) z)
      have h_id (S : Set (ℝ × ℝ)) : (AffineEquiv.constVAdd ℝ (ℝ × ℝ) z) '' ((-z) +ᵥ S) = S := by
        ext y; simp [mem_vadd_set]
      rwa [h_id, h_id] at hout

/-- Schäffer's homothetic boundary intersection theorem: in any two-dimensional real normed space
$V$, for any compact convex subset $D_1 \subseteq V$, positive dilation factor $c > 0$, and
translation vector $v \in V$, the boundaries $\partial D_1$ and $\partial(c D_1 + v)$ satisfy
`Convex.BoundaryInterOutcome`. -/
theorem boundaryInterOutcome_frontier_homothety {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2) {D₁ D₂ : Set V}
    (hD₁_comp : IsCompact D₁) (hD₁_conv : Convex ℝ D₁) {c : ℝ} (hc : 0 < c) (v : V)
    (hD₂ : D₂ = (fun x : V ↦ c • x + v) '' D₁) :
    BoundaryInterOutcome (frontier D₁) (frontier D₂) := by
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hdim
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (hdim.trans (by simp : Module.finrank ℝ (ℝ × ℝ) = 2).symm)
  let he := e.toHomeomorph
  have hD₂'_eq : he '' D₂ = (fun x : ℝ × ℝ ↦ c • x + e v) '' (he '' D₁) := by
    rw [hD₂, ← image_comp, ← image_comp]
    exact image_congr fun x _ ↦ by simp [he, Function.comp_apply, map_add, map_smul]
  have hout' := boundaryInterOutcome_frontier_homothety_prod (hD₁_comp.image he.continuous)
    (hD₁_conv.linear_image e.toLinearMap) hc (e v) hD₂'_eq
  rw [(he.image_frontier D₁).symm, (he.image_frontier D₂).symm] at hout'
  have hout := hout'.image_affineEquiv e.symm.toLinearEquiv.toAffineEquiv
  have h_id (S : Set V) : e.symm.toLinearEquiv.toAffineEquiv '' (he '' S) = S :=
    e.toLinearEquiv.toEquiv.symm_image_image S
  rwa [h_id, h_id] at hout

/-- Unit-scale translation case of Schäffer's theorem in any two-dimensional real normed space. -/
theorem boundaryInterOutcome_frontier_vadd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {K : Set V} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (v : V) : BoundaryInterOutcome (frontier K) (frontier (v +ᵥ K)) := by
  by_cases hv : v = 0
  · exact .eq (by simp [hv])
  · obtain ⟨K₁, K₂, hd, hu, h₁, h₂⟩ :=
      frontier_inter_vadd_eq_union_two_disjoint hdim hK_comp hK_conv hv
    exact boundaryInterOutcome_of_two_empty_or_seg hd hu h₁ h₂

/-- In any two-dimensional real normed space, the boundary intersection of a compact convex body
$K$ with any distinct positive homothety $K' = \{c + r x : x \in K\}$ ($r > 0$, $K' \ne K$) is a
union of at most two closed line segments. -/
theorem isAtMostTwoSegments_frontier_homothety {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2) {K K' : Set V}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {c : V} {r : ℝ} (hr : 0 < r)
    (hK' : K' = (fun x : V ↦ c + r • x) '' K) (hne : K' ≠ K) :
    IsAtMostTwoSegments (frontier K ∩ frontier K') :=
  (boundaryInterOutcome_frontier_homothety hdim hK_comp hK_conv hr c
    (hK'.trans (image_congr fun x _ ↦ add_comm c (r • x)))).isAtMostTwoSegments_of_ne
    (frontier_ne_frontier_homothety_of_ne hK_comp hK_conv hr hK' hne)

/-- In any nontrivial real normed space, a sphere of positive radius is distinct from any sphere
with a different center–radius pair. -/
theorem sphere_ne_sphere_of_ne {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {p q : V} {r s : ℝ} (hr : 0 < r) (hne : (p, r) ≠ (q, s)) : sphere p r ≠ sphere q s := by
  intro heq
  have hpm {u : V} (hu : ‖u‖ = 1) {ε : ℝ} (hε : |ε| = 1) : ‖p + (ε * r) • u - q‖ = s := by
    have : p + (ε * r) • u ∈ sphere q s := heq ▸ by
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_mul, hε, one_mul, abs_of_pos hr, hu, mul_one]
    rwa [mem_sphere, dist_eq_norm] at this
  have hunit {w : V} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  by_cases hpq : p = q
  · subst hpq; obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have h := hpm (hunit hw) (ε := 1) (by norm_num)
    rw [add_sub_cancel_left, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hunit hw,
      mul_one] at h
    exact hne (Prod.ext rfl h)
  · let d : ℝ := ‖p - q‖; have hd : 0 < d := norm_sub_pos_iff.mpr hpq
    let u : V := d⁻¹ • (p - q); have hu : ‖u‖ = 1 := hunit (sub_ne_zero.mpr hpq)
    have hpq_eq : p - q = d • u := (smul_inv_smul₀ hd.ne' (p - q)).symm
    have hε (ε : ℝ) (hε : |ε| = 1) : |d + ε * r| = s := by
      have h := hpm hu hε
      have hlin : p + (ε * r) • u - q = (d + ε * r) • u := by
        rw [add_sub_right_comm, hpq_eq, ← add_smul]
      rwa [hlin, norm_smul, Real.norm_eq_abs, hu, mul_one] at h
    have h1 : d + r = s := by
      have h := hε 1 (by norm_num); rwa [one_mul, abs_of_pos (by linarith)] at h
    have h2 : |d - r| = s := by
      have h := hε (-1) (by norm_num); rwa [neg_one_mul, ← sub_eq_add_neg] at h
    rcases le_or_gt r d with hle | hgt
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h2; linarith
    · rw [abs_of_neg (sub_neg.mpr hgt)] at h2; linarith

/-- Schäffer's theorem for spheres: in any two-dimensional real normed space, any two spheres of
positive radii satisfy `Convex.BoundaryInterOutcome`. -/
theorem boundaryInterOutcome_sphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) (p q : V) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    BoundaryInterOutcome (sphere p r) (sphere q s) := by
  have : FiniteDimensional ℝ V := .of_finrank_eq_succ hdim
  have : ProperSpace V := FiniteDimensional.proper_real V
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  let c : ℝ := s / r; let v : V := q - c • p; have hc : 0 < c := div_pos hs hr
  have hD₂ : closedBall q s = (fun x : V ↦ c • x + v) '' closedBall p r := by
    ext y; simp only [mem_closedBall, dist_eq_norm, mem_image]
    refine ⟨fun hy ↦ ⟨c⁻¹ • (y - q) + p, ?_,
        by dsimp [v]; rw [smul_add, smul_inv_smul₀ hc.ne']; abel⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
    · rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      exact (mul_le_mul_of_nonneg_left hy (inv_pos.mpr hc).le).trans_eq
        (by dsimp [c]; rw [inv_div, div_mul_cancel₀ r hs.ne'])
    · rw [← hxy, show c • x + v - q = c • (x - p) by dsimp [v]; module, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left hx hc.le).trans_eq (div_mul_cancel₀ s hr.ne')
  have hout := boundaryInterOutcome_frontier_homothety hdim (isCompact_closedBall p r)
    (convex_closedBall p r) hc v hD₂
  rwa [frontier_closedBall p hr.ne', frontier_closedBall q hs.ne'] at hout

/-- In any two-dimensional real normed space, the intersection of two distinct spheres of positive
radii is a union of at most two closed line segments. -/
theorem isAtMostTwoSegments_sphere_inter {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hdim : Module.finrank ℝ V = 2) {p q : V} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hne : (p, r) ≠ (q, s)) : IsAtMostTwoSegments (sphere p r ∩ sphere q s) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ V)
  exact (boundaryInterOutcome_sphere hdim p q hr hs).isAtMostTwoSegments_of_ne
    (sphere_ne_sphere_of_ne hr hne)

/-- Two-point sphere intersection extraction: in any two-dimensional real normed space, if two
distinct spheres of positive radii meet at distinct points $a \ne b$ neither of which belongs to
any proper closed line segment in $S(p, r) \cap S(q, s)$, then $S(p, r) \cap S(q, s) = \{a, b\}$. -/
theorem sphere_inter_eq_pair_of_not_mem_proper_segment {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (hdim : Module.finrank ℝ V = 2) {p q a b : V} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hne : (p, r) ≠ (q, s)) (hab : a ≠ b)
    (ha : a ∈ sphere p r ∩ sphere q s) (hb : b ∈ sphere p r ∩ sphere q s)
    (ha_seg : ∀ x y : V, x ≠ y → segment ℝ x y ⊆ sphere p r ∩ sphere q s → a ∉ segment ℝ x y)
    (hb_seg : ∀ x y : V, x ≠ y → segment ℝ x y ⊆ sphere p r ∩ sphere q s → b ∉ segment ℝ x y) :
    sphere p r ∩ sphere q s = {a, b} :=
  (isAtMostTwoSegments_sphere_inter hdim hr hs hne).eq_pair_of_not_mem_proper_segment hab ha hb
    ha_seg hb_seg

end SchafferTheorem

/-! ### 4. Sharpness, non-vacuity, and non-tautology witnesses -/

section Witnesses

/-- Sharpness witness in the $L^\infty$ plane $\mathbb{R} \times \mathbb{R}$: the boundaries of
the two translated unit squares $\overline{B}((0, 0), 1)$ and $\overline{B}((1, 0), 1)$ intersect
in the two disjoint proper closed segments $[(0, 1), (1, 1)]$ and $[(0, -1), (1, -1)]$. -/
theorem sphere_inter_sphere_unitSquare_translate :
    sphere ((0 : ℝ), (0 : ℝ)) 1 ∩ sphere ((1 : ℝ), (0 : ℝ)) 1 =
      segment ℝ ((0 : ℝ), (1 : ℝ)) (1, 1) ∪ segment ℝ ((0 : ℝ), (-1 : ℝ)) (1, -1) := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_sphere, Prod.dist_eq, Real.dist_eq, sub_zero, mem_union,
    segment_eq_image, mem_image, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  have hseg {s t : ℝ} (hs : |s| = 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      max |(1 - t) * 0 + t * 1| |(1 - t) * s + t * s| = 1 ∧
      max |(1 - t) * 0 + t * 1 - 1| |(1 - t) * s + t * s| = 1 := by
    rw [show (1 - t) * s + t * s = s by ring, hs]
    exact ⟨max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx : x ∈ Icc (0 : ℝ) 1 := by
      have := abs_le.mp ((le_max_left _ _).trans_eq h1)
      have := abs_le.mp ((le_max_left _ _).trans_eq h2); exact ⟨by linarith, by linarith⟩
    have hy : |y| = 1 := (eq_or_lt_of_le ((le_max_right _ _).trans_eq h1)).elim id fun hlt ↦ by
      have h1' : |x| = 1 := by rcases max_choice |x| |y| with hm | hm <;> linarith
      have h2' : |x - 1| = 1 := by rcases max_choice |x - 1| |y| with hm | hm <;> linarith
      rcases eq_or_eq_neg_of_abs_eq h1' with rfl | rfl <;> norm_num at h2'
    exact (eq_or_eq_neg_of_abs_eq hy).imp (fun h ↦ ⟨x, hx, by ring, by rw [h]; ring⟩)
      (fun h ↦ ⟨x, hx, by ring, by rw [h]; ring⟩)
  · rcases h with ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩ <;>
      exact hseg (by norm_num) ht0 ht1

/-- Sharpness witness for the non-collinear vee case in the $L^\infty$ plane
$\mathbb{R} \times \mathbb{R}$: the boundaries of the homothetic squares
$\overline{B}((0, 0), 1)$ and $\overline{B}((1/2, 1/2), 1/2)$ intersect in the non-collinear vee
$[(1, 1), (0, 1)] \cup [(1, 1), (1, 0)]$. -/
theorem sphere_inter_sphere_unitSquare_scale :
    sphere ((0 : ℝ), (0 : ℝ)) 1 ∩ sphere ((1 / 2 : ℝ), (1 / 2 : ℝ)) (1 / 2) =
      segment ℝ ((1 : ℝ), (1 : ℝ)) (0, 1) ∪ segment ℝ ((1 : ℝ), (1 : ℝ)) (1, 0) := by
  ext ⟨x, y⟩
  simp only [mem_inter_iff, mem_sphere, Prod.dist_eq, Real.dist_eq, sub_zero, mem_union,
    segment_eq_image, mem_image, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  have hseg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      max |(1 - t) * 1 + t * 0| |(1 - t) * 1 + t * 1| = 1 ∧
      max |(1 - t) * 1 + t * 0 - 1 / 2| |(1 - t) * 1 + t * 1 - 1 / 2| = 1 / 2 := by
    rw [show (1 - t) * 1 + t * 1 = 1 by ring, abs_one,
      show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num]
    exact ⟨max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩),
      max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hx01 := abs_le.mp ((le_max_left _ _).trans_eq h2)
    have hy01 := abs_le.mp ((le_max_right _ _).trans_eq h2)
    have hmax : max x y = 1 := by
      rwa [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
    exact (max_choice x y).elim
      (fun _ ↦ .inr ⟨1 - y, ⟨by linarith, by linarith⟩, by linarith, by ring⟩)
      (fun _ ↦ .inl ⟨1 - x, ⟨by linarith, by linarith⟩, by ring, by linarith⟩)
  · rcases h with ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl, rfl⟩
    · exact hseg ht0 ht1
    · rw [max_comm |(1 - t) * 1 + t * 1|, max_comm |(1 - t) * 1 + t * 1 - 1 / 2|]
      exact hseg ht0 ht1

private lemma not_isAtMostTwoSegments_three_points :
    ¬ IsAtMostTwoSegments ({((0 : ℝ), (0 : ℝ)), (1, 0), (0, 1)} : Set (ℝ × ℝ)) := by
  let S : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  have hS_fin : S.Finite := ((finite_singleton _).insert _).insert _
  have hno_seg {a b : ℝ × ℝ} (hab : a ≠ b) (hsub : segment ℝ a b ⊆ S) : False := by
    have hf_inj : Function.Injective (fun t : ℝ ↦ (1 - t) • a + t • b) := fun t₁ t₂ h ↦
      sub_eq_zero.mp ((smul_eq_zero.mp (by
        calc (t₁ - t₂) • (b - a) = ((1 - t₁) • a + t₁ • b) - ((1 - t₂) • a + t₂ • b) := by module
          _ = 0 := sub_eq_zero.mpr h)).resolve_right (sub_ne_zero.mpr hab.symm))
    exact ((Icc_infinite (zero_lt_one' ℝ)).image hf_inj.injOn)
      (by rw [← segment_eq_image]; exact hS_fin.subset hsub)
  intro hS
  have heq : S = {(0, 0), (1, 0)} :=
    hS.eq_pair_of_not_mem_proper_segment (fun h ↦ zero_ne_one (congrArg Prod.fst h)) (by simp)
      (by simp) (fun _ _ hab hs _ ↦ hno_seg hab hs) (fun _ _ hab hs _ ↦ hno_seg hab hs)
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ ({((0 : ℝ), (0 : ℝ)), (1, 0)} : Set (ℝ × ℝ)) :=
    heq ▸ (by simp [S])
  simp at hmem

/-- Non-vacuity and non-tautology witnesses for `IsNoncollinearVee`, `IsAtMostTwoSegments`, and
`BoundaryInterOutcome`. -/
theorem exists_isNoncollinearVee : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (K : Set E), IsNoncollinearVee K :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance,
    segment ℝ (0, 0) (1, 0) ∪ segment ℝ (0, 0) (0, 1), (0, 0), (1, 0), (0, 1),
    fun h ↦ one_ne_zero (congrArg Prod.fst h), fun h ↦ one_ne_zero (congrArg Prod.snd h),
    not_collinear_of_det_ne_zero (by norm_num), rfl⟩

theorem exists_not_isNoncollinearVee : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (K : Set E), ¬ IsNoncollinearVee K :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ∅,
    fun ⟨p, a, _, _, _, _, h⟩ ↦ notMem_empty p (h.symm ▸ .inl (left_mem_segment ℝ p a))⟩

theorem exists_isAtMostTwoSegments : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (S : Set E), IsAtMostTwoSegments S :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance,
    sphere ((0 : ℝ), (0 : ℝ)) 1 ∩ sphere ((1 : ℝ), (0 : ℝ)) 1,
    isAtMostTwoSegments_sphere_inter (by simp) one_pos one_pos
      (fun h ↦ zero_ne_one (congrArg (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) h))⟩

theorem exists_not_isAtMostTwoSegments : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (S : Set E), ¬ IsAtMostTwoSegments S :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, {(0, 0), (1, 0), (0, 1)},
    not_isAtMostTwoSegments_three_points⟩

theorem exists_boundaryInterOutcome : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (_ : TopologicalSpace E) (S₁ S₂ : Set E), BoundaryInterOutcome S₁ S₂ :=
  ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    sphere (0, 0) 1, sphere (1, 0) 1, boundaryInterOutcome_sphere (by simp) (0, 0) (1, 0)
      one_pos one_pos⟩

theorem exists_not_boundaryInterOutcome : ∃ (E : Type) (_ : Nontrivial E) (_ : AddCommGroup E)
    (_ : Module ℝ E) (_ : TopologicalSpace E) (S₁ S₂ : Set E), ¬ BoundaryInterOutcome S₁ S₂ := by
  let S₁ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}
  let S₂ : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, S₁, S₂, fun h ↦ ?_⟩
  have hne : S₁ ≠ S₂ := fun heq ↦ by
    have : ((1 : ℝ), (1 : ℝ)) ∈ S₁ := heq ▸ (by simp [S₂]); simp [S₁] at this
  have hinter : S₁ ∩ S₂ = S₁ :=
    inter_eq_left.mpr fun x hx ↦ by rcases hx with rfl | rfl | rfl <;> simp [S₂]
  have htwo : IsAtMostTwoSegments S₁ := hinter ▸ h.isAtMostTwoSegments_of_ne hne
  exact not_isAtMostTwoSegments_three_points htwo

end Witnesses

end Convex
