module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Combinatorics.OrderPolytope.ChainPolytope

import Mathlib.Analysis.Convex.Segment
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith

/-!
# Edge Characterizations and Edge-Count Equality for Order and Chain Polytopes

This module characterizes the 1-dimensional faces (edges) of the order polytope $\mathcal{O}(P)$
and the chain polytope $\mathcal{C}(P)$ of a finite partially ordered set $P$, constructs the
explicit bijection of Hibi–Li–Sahara–Shikama between the edges of $\mathcal{O}(P)$ and the edges
of $\mathcal{C}(P)$, and deduces that $f_1(\mathcal{O}(P)) = f_1(\mathcal{C}(P))$ for every finite
poset $P$.

## Main declarations

- `Order.IsCompConnected`, `Order.isCompConnected_def`, `Order.isCompConnected_iff`,
  `Order.isCompConnected_iff_not_exists_partition`, `Order.isCompConnected_singleton`,
  `Order.not_isCompConnected_empty`, `Order.isCompConnected_orderIso`: comparability-graph
  connectivity for subsets of a poset.
- `Order.isEdge_orderPolytope_iff`: exact characterization of edges of $\mathcal{O}(P)$ as segments
  `convexHull ℝ {U₁.charVec, U₂.charVec}` for pairs of upper sets `U₁ ⊂ U₂` with
  comparability-connected difference `U₂ \ U₁`.
- `Order.isEdge_chainPolytope_iff`: exact characterization of edges of $\mathcal{C}(P)$ as segments
  `convexHull ℝ {A₁.charVec, A₂.charVec}` for distinct antichains `A₁ ≠ A₂` with
  comparability-connected symmetric difference `symmDiff A₁ A₂`.
- `Order.orderPolytopeEdgeEquivChainPolytopeEdge`: explicit bijection between the edges of
  $\mathcal{O}(P)$ and the edges of $\mathcal{C}(P)$ (Hibi–Li–Sahara–Shikama).
- `Order.faceCount_orderPolytope_one_eq_chainPolytope`: $f_1(\mathcal{O}(P)) = f_1(\mathcal{C}(P))$
  for every finite poset $P$.
- Concrete witnesses on `Fin 2` and `Order.Antichain.DiscreteTwo`:
  `Order.isEdge_orderPolytope_fin_two`, `Order.not_isEdge_orderPolytope_discreteTwo_diag`,
  `Order.isEdge_chainPolytope_fin_two`, `Order.not_isEdge_chainPolytope_discreteTwo_diag`.
-/

open Set

namespace Order

/-! ### Comparability-graph connectivity -/

@[expose] public section

section CompConnected

variable {P : Type*} [LE P]

/-- A subset `s : Set P` is **comparability-connected** (`Order.IsCompConnected s`) if it is
nonempty and every pair of elements in `s` is joined by a finite path of pairwise comparable
elements inside `s`. -/
def IsCompConnected (s : Set P) : Prop :=
  s.Nonempty ∧
    ∀ x ∈ s, ∀ y ∈ s,
      Relation.ReflTransGen (fun a b : P ↦ a ∈ s ∧ b ∈ s ∧ (a ≤ b ∨ b ≤ a)) x y

/-- Definitional characterization of `Order.IsCompConnected`. -/
theorem isCompConnected_def (s : Set P) :
    IsCompConnected s =
      (s.Nonempty ∧
        ∀ x ∈ s, ∀ y ∈ s,
          Relation.ReflTransGen (fun a b : P ↦ a ∈ s ∧ b ∈ s ∧ (a ≤ b ∨ b ≤ a)) x y) := rfl

@[simp, grind =] theorem isCompConnected_iff {s : Set P} :
    IsCompConnected s ↔
      s.Nonempty ∧
        ∀ x ∈ s, ∀ y ∈ s,
          Relation.ReflTransGen (fun a b : P ↦ a ∈ s ∧ b ∈ s ∧ (a ≤ b ∨ b ≤ a)) x y := Iff.rfl

/-- Every singleton subset `{x}` is comparability-connected. -/
theorem isCompConnected_singleton (x : P) : IsCompConnected ({x} : Set P) :=
  ⟨Set.singleton_nonempty x, fun _ ha _ hb ↦ by rw [ha, hb]⟩

/-- The empty set is not comparability-connected. -/
theorem not_isCompConnected_empty : ¬ IsCompConnected (∅ : Set P) := fun h ↦ h.1.ne_empty rfl

private lemma isCompConnected_image_orderIso {A B : Type*} [LE A] [LE B] (f : A ≃o B)
    {t : Set A} (h : IsCompConnected t) : IsCompConnected (f '' t) := by
  refine ⟨h.1.image f, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hpath := h.2 x hx y hy; clear hy
  induction hpath with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail ⟨⟨_, h.1, rfl⟩, ⟨_, h.2.1, rfl⟩, h.2.2.imp f.map_rel_iff.mpr f.map_rel_iff.mpr⟩

/-- Order isomorphisms preserve comparability-graph connectivity. -/
theorem isCompConnected_orderIso {Q : Type*} [LE Q] (e : P ≃o Q) {s : Set P} :
    IsCompConnected (e '' s) ↔ IsCompConnected s :=
  ⟨fun h ↦ by simpa [Set.image_image] using isCompConnected_image_orderIso e.symm h,
   isCompConnected_image_orderIso e⟩

private lemma reflTransGen_comp_symm {s : Set P} {a b : P}
    (h : Relation.ReflTransGen (fun u v : P ↦ u ∈ s ∧ v ∈ s ∧ (u ≤ v ∨ v ≤ u)) a b) :
    Relation.ReflTransGen (fun u v : P ↦ u ∈ s ∧ v ∈ s ∧ (u ≤ v ∨ v ≤ u)) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact (Relation.ReflTransGen.single ⟨hs.2.1, hs.1, hs.2.2.symm⟩).trans ih

/-- Partition characterization of `Order.IsCompConnected`: a subset `s` is comparability-connected
if and only if it is nonempty and cannot be split into two nonempty disjoint subsets `s₁, s₂` with
no comparable pair between `s₁` and `s₂`. -/
theorem isCompConnected_iff_not_exists_partition {s : Set P} :
    IsCompConnected s ↔
      s.Nonempty ∧
        ¬ ∃ s₁ s₂ : Set P,
          s₁.Nonempty ∧ s₂.Nonempty ∧ Disjoint s₁ s₂ ∧ s₁ ∪ s₂ = s ∧
            ∀ a ∈ s₁, ∀ b ∈ s₂, ¬ a ≤ b ∧ ¬ b ≤ a := by
  let R : P → P → Prop := fun a b ↦ a ∈ s ∧ b ∈ s ∧ (a ≤ b ∨ b ≤ a)
  constructor
  · rintro ⟨hne, hconn⟩
    refine ⟨hne, ?_⟩
    rintro ⟨s₁, s₂, ⟨x, hx⟩, ⟨y, hy⟩, hdisj, hunion, hinc⟩
    have hmem : ∀ z, Relation.ReflTransGen R x z → z ∈ s₁ := fun z hxz ↦ by
      induction hxz with
      | refl => exact hx
      | @tail u v _ huv hu₁ =>
        exact (hunion ▸ huv.2.1 : v ∈ s₁ ∪ s₂).elim id fun hv₂ ↦
          False.elim (huv.2.2.elim (hinc u hu₁ v hv₂).1 (hinc u hu₁ v hv₂).2)
    exact Set.disjoint_left.mp hdisj
      (hmem y (hconn x (hunion ▸ Or.inl hx) y (hunion ▸ Or.inr hy))) hy
  · rintro ⟨⟨x₀, hx₀⟩, hnopart⟩
    refine ⟨⟨x₀, hx₀⟩, fun x hx y hy ↦ ?_⟩
    have hreach : ∀ z ∈ s, Relation.ReflTransGen R x₀ z := fun z hz ↦ by
      by_contra hnot
      refine hnopart ⟨{w ∈ s | Relation.ReflTransGen R x₀ w},
        {w ∈ s | ¬ Relation.ReflTransGen R x₀ w}, ⟨x₀, hx₀, .refl⟩, ⟨z, hz, hnot⟩,
        Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 ha.2, ?_, fun a ha b hb ↦
          ⟨fun hab ↦ hb.2 (ha.2.tail ⟨ha.1, hb.1, Or.inl hab⟩),
           fun hba ↦ hb.2 (ha.2.tail ⟨ha.1, hb.1, Or.inr hba⟩)⟩⟩
      ext w; simp only [Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.elim And.left And.left, fun hw ↦
        (em _).imp (fun h ↦ ⟨hw, h⟩) (fun h ↦ ⟨hw, h⟩)⟩
    exact (reflTransGen_comp_symm (hreach x hx)).trans (hreach y hy)

private lemma exists_ne_comp_of_isCompConnected {s : Set P} (hs : IsCompConnected s)
    (hnt : s.Nontrivial) {x : P} (hx : x ∈ s) : ∃ w ∈ s, w ≠ x ∧ (x ≤ w ∨ w ≤ x) := by
  by_contra hno; push Not at hno
  obtain ⟨y, hys, hyx⟩ := hnt.exists_ne x
  exact (isCompConnected_iff_not_exists_partition.mp hs).2
    ⟨{x}, s \ {x}, Set.singleton_nonempty x, ⟨y, hys, hyx⟩,
      Set.disjoint_left.mpr fun _ ha hb ↦ hb.2 ha,
      Set.union_sdiff_cancel (Set.singleton_subset_iff.mpr hx), fun a ha b hb ↦ by
        rw [Set.mem_singleton_iff] at ha; subst ha; exact hno b hb.1 hb.2⟩

private lemma eq_on_of_isCompConnected {s : Set P} (hs : IsCompConnected s) {f : P → ℝ}
    (hstep : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → f a = f b) {x y : P} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have hpath := hs.2 x hx y hy; clear hy
  induction hpath with
  | refl => rfl
  | tail _ h ih =>
    exact ih.trans (h.2.2.elim (hstep _ h.1 _ h.2.1) (fun hba ↦ (hstep _ h.2.1 _ h.1 hba).symm))

end CompConnected

end

/-! ### Convex geometry helpers for 1-dimensional polytopes -/

section OneDimPolytope

private lemma mem_convexHull_pair_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {u v x : E} :
    x ∈ convexHull ℝ ({u, v} : Set E) ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1 - t) • u + t • v := by
  rw [convexHull_pair]
  exact ⟨fun ⟨a, b, _, hb, hab, h⟩ ↦ ⟨b, hb, by linarith, by rw [← h, show a = 1 - b by linarith]⟩,
    fun ⟨t, ht0, ht1, h⟩ ↦ ⟨1 - t, t, by linarith, ht0, by ring, h.symm⟩⟩

private lemma eq_or_eq_of_mem_convexHull_pair_of_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Q : Set E} {u v w : E} (hu : u ∈ Q) (hv : v ∈ Q) (hw : w ∈ Q.extremePoints ℝ)
    (hw_mem : w ∈ convexHull ℝ ({u, v} : Set E)) : w = u ∨ w = v := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := convexHull_pair (𝕜 := ℝ) u v ▸ hw_mem
  rcases ha.eq_or_lt with rfl | ha'
  · exact Or.inr (by
      rw [zero_smul, zero_add, show b = 1 by linarith, one_smul] at hcomb; exact hcomb.symm)
  · rcases hb.eq_or_lt with rfl | hb'
    · exact Or.inl (by
        rw [zero_smul, add_zero, show a = 1 by linarith, one_smul] at hcomb; exact hcomb.symm)
    · exact Or.inl (hw.2 hu hv ⟨a, b, ha', hb', hab, hcomb⟩).symm

private lemma eq_or_eq_of_midpoint_face {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {Q : Set E} {u v w₁ w₂ : E}
    (hF : Convex.IsFace Q (convexHull ℝ ({u, v} : Set E)))
    (hu : u ∈ Q) (hv : v ∈ Q) (hw₁ : w₁ ∈ Q.extremePoints ℝ) (hw₂ : w₂ ∈ Q)
    (hmid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) :
    w₁ = u ∨ w₁ = v := by
  have hmem : (1 - (1 / 2 : ℝ)) • w₁ + (1 / 2 : ℝ) • w₂ ∈ convexHull ℝ ({u, v} : Set E) := by
    rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, hmid]
    exact mem_convexHull_pair_iff.mpr ⟨1 / 2, by norm_num, by norm_num, by norm_num⟩
  exact eq_or_eq_of_mem_convexHull_pair_of_extreme hu hv hw₁
    (hF.mem_left_of_open_combo hw₁.1 hw₂ (t := 1 / 2) ⟨by norm_num, by norm_num⟩ hmem)

private lemma pair_eq_of_convexHull_eq {α E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {Q : Set E} {f : α → E} (hf : Function.Injective f)
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂)
    (ha₁ : f a₁ ∈ Q.extremePoints ℝ) (ha₂ : f a₂ ∈ Q.extremePoints ℝ)
    (hb₁ : f b₁ ∈ Q.extremePoints ℝ) (hb₂ : f b₂ ∈ Q.extremePoints ℝ)
    (hface : Convex.IsFace Q (convexHull ℝ ({f a₁, f a₂} : Set E)))
    (heq : convexHull ℝ ({f a₁, f a₂} : Set E) = convexHull ℝ ({f b₁, f b₂} : Set E)) :
    (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁) := by
  have hext : ∀ {u v : E}, u ∈ Q.extremePoints ℝ → v ∈ Q.extremePoints ℝ →
      Convex.IsFace Q (convexHull ℝ ({u, v} : Set E)) →
      (convexHull ℝ ({u, v} : Set E)).extremePoints ℝ = {u, v} := fun hu hv hfc ↦ by
    rw [hfc.extremePoints_eq]
    exact Set.Subset.antisymm
      (fun _ hw ↦ eq_or_eq_of_mem_convexHull_pair_of_extreme hu.1 hv.1 hw.1 hw.2)
      (Set.pair_subset ⟨hu, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩
        ⟨hv, subset_convexHull ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩)
  have hset : ({f a₁, f a₂} : Set E) = {f b₁, f b₂} := by
    rw [← hext ha₁ ha₂ hface, ← hext hb₁ hb₂ (heq ▸ hface), heq]
  rcases (hset ▸ Set.mem_insert _ _ : f a₁ ∈ ({f b₁, f b₂} : Set E)) with h1 | h1 <;>
    rcases (hset ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _) :
      f a₂ ∈ ({f b₁, f b₂} : Set E)) with h2 | h2
  · exact False.elim (ha (hf (h1.trans h2.symm)))
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩
  · exact False.elim (ha (hf (h1.trans h2.symm)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma isEdge_convexHull_pair_of_extreme {Q : Set E} (hQ : Convex.IsPolytope Q)
    {u v : E} (huv : u ≠ v) (hu : u ∈ Q) (hv : v ∈ Q)
    (hext : ∀ y ∈ Q, ∀ z ∈ Q, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      a • y + b • z = (1 - t) • u + t • v → y ∈ convexHull ℝ ({u, v} : Set E)) :
    Convex.IsEdge Q (convexHull ℝ ({u, v} : Set E)) := by
  have hdim : Convex.affineDim (convexHull ℝ ({u, v} : Set E)) = 1 := by
    have hvec : vectorSpan ℝ (convexHull ℝ ({u, v} : Set E)) = Submodule.span ℝ {u - v} := by
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, vectorSpan_pair]; rfl
    rw [Convex.affineDim_def, hvec, finrank_span_singleton (sub_ne_zero.mpr huv)]
  rw [Convex.isEdge_iff, Convex.isKFace_iff]
  refine ⟨?_, ⟨u, subset_convexHull ℝ _ (Set.mem_insert _ _)⟩, hdim⟩
  rw [hQ.isFace_iff_isExtreme (convex_convexHull ℝ _)]
  refine ⟨convexHull_min (Set.pair_subset hu hv) hQ.convex, fun y hy z hz x hx hseg ↦ ?_⟩
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_convexHull_pair_iff.mp hx
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  exact hext y hy z hz t ht0 ht1 a b ha hb hab hcomb

private lemma isEdge_eq_convexHull_pair {Q F : Set E} (hQ : Convex.IsPolytope Q)
    (hF : Convex.IsEdge Q F) :
    ∃ v₁ ∈ Q.extremePoints ℝ, ∃ v₂ ∈ Q.extremePoints ℝ,
      v₁ ≠ v₂ ∧ F = convexHull ℝ ({v₁, v₂} : Set E) := by
  rcases (Convex.isEdge_iff.trans Convex.isKFace_iff).mp hF with ⟨hFface, _, hFdim⟩
  have hF_hull : F = convexHull ℝ (F.extremePoints ℝ) :=
    (hQ.of_isFace hFface).convexHull_extremePoints
  have hnot_sub : ¬ (F.extremePoints ℝ).Subsingleton := fun hsub ↦ by
    have hFsub : F.Subsingleton := hsub.eq_empty_or_singleton.elim
      (fun h ↦ by rw [hF_hull, h, convexHull_empty]; exact Set.subsingleton_empty)
      (fun ⟨v, h⟩ ↦ by rw [hF_hull, h, convexHull_singleton]; exact Set.subsingleton_singleton)
    have := Convex.affineDim_eq_zero_iff_subsingleton.mpr hFsub; omega
  obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Set.not_subsingleton_iff.mp hnot_sub
  have hext_pair : F.extremePoints ℝ = {v₁, v₂} := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.pair_subset hv₁ hv₂)
    by_contra hnot; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
    have hspan : Submodule.span ℝ {v₂ - v₁} = vectorSpan ℝ F :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (vsub_mem_vectorSpan ℝ hv₂.1 hv₁.1)))
        (by rw [finrank_span_singleton (sub_ne_zero.mpr hne.symm), ← Convex.affineDim_def, hFdim])
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      (hspan.symm ▸ vsub_mem_vectorSpan ℝ hw.1 hv₁.1)
    rw [vsub_eq_sub] at ht
    have ht0 : t ≠ 0 := fun h0 ↦ hnot.1 (sub_eq_zero.mp (by rw [← ht, h0, zero_smul]))
    have ht1 : t ≠ 1 := fun h1 ↦
      hnot.2 (sub_left_inj.mp (by rw [← ht, h1, one_smul] : w - v₁ = v₂ - v₁))
    have hw_eq : w = (1 - t) • v₁ + t • v₂ := by
      have h1 : w - v₁ = t • v₂ - t • v₁ := by rw [← ht, smul_sub]
      rw [← add_sub_cancel v₁ w, h1, sub_smul, one_smul]; abel
    rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
    · have hd : 0 < 1 - t := by linarith
      refine hnot.1 (hv₁.2 hw.1 hv₂.1 ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr hd,
        mul_pos (neg_pos.mpr ht_neg) (inv_pos.mpr hd), by field_simp; ring, ?_⟩)
      rw [hw_eq, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul, inv_mul_cancel₀ hd.ne',
        one_smul, show (1 - t)⁻¹ * t + -t * (1 - t)⁻¹ = 0 by ring, zero_smul, add_zero]
    · rcases lt_or_gt_of_ne ht1 with ht_lt1 | ht_gt1
      · exact hnot.1 (hw.2 hv₁.1 hv₂.1 ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t,
          hw_eq.symm⟩).symm
      · refine hne (hv₂.2 hv₁.1 hw.1 ⟨(t - 1) / t, t⁻¹, div_pos (sub_pos.mpr ht_gt1) ht_pos,
          inv_pos.mpr ht_pos, by field_simp; ring, ?_⟩)
        rw [hw_eq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
          inv_mul_cancel₀ ht_pos.ne', one_smul,
          show (t - 1) / t + t⁻¹ * (1 - t) = 0 by field_simp; ring, zero_smul, zero_add]
  exact ⟨v₁, (hFface.extremePoints_eq ▸ hv₁).1, v₂, (hFface.extremePoints_eq ▸ hv₂).1, hne,
    by rw [hF_hull, hext_pair]⟩

end OneDimPolytope

/-! ### Edges of the order polytope $\mathcal{O}(P)$ -/

section OrderPolytopeEdges

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Exact edge characterization of the order polytope $\mathcal{O}(P)$: a subset `F ⊆ (P → ℝ)` is
an edge (`Convex.IsEdge (orderPolytope P) F`) if and only if there exist upper sets `U₁, U₂` of
`P` with `(U₁ : Set P) ⊂ (U₂ : Set P)` such that `(U₂ : Set P) \ (U₁ : Set P)` is
comparability-connected and `F = convexHull ℝ {U₁.charVec, U₂.charVec}`. -/
public theorem isEdge_orderPolytope_iff {F : Set (P → ℝ)} :
    Convex.IsEdge (orderPolytope P) F ↔
      ∃ U₁ U₂ : UpperSet P,
        (U₁ : Set P) ⊂ (U₂ : Set P) ∧
        IsCompConnected ((U₂ : Set P) \ (U₁ : Set P)) ∧
        F = convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ)) := by
  have := Fintype.ofFinite P
  constructor
  · intro hF
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne, hFeq⟩ :=
      isEdge_eq_convexHull_pair (isPolytope_orderPolytope P) hF
    rw [extremePoints_orderPolytope] at hv₁ hv₂
    obtain ⟨V₁, rfl⟩ := hv₁; obtain ⟨V₂, rfl⟩ := hv₂
    have hVne : V₁ ≠ V₂ := fun h ↦ hvne (congrArg UpperSet.charVec h)
    have hFface : Convex.IsFace (orderPolytope P) F := (Convex.isEdge_iff.mp hF).1
    have hnested : (V₁ : Set P) ⊆ (V₂ : Set P) ∨ (V₂ : Set P) ⊆ (V₁ : Set P) := by
      by_contra hnot; push Not at hnot; obtain ⟨h12, h21⟩ := hnot
      let W₁ : UpperSet P := ⟨(V₁ : Set P) ∩ (V₂ : Set P), V₁.upper'.inter V₂.upper'⟩
      let W₂ : UpperSet P := ⟨(V₁ : Set P) ∪ (V₂ : Set P), V₁.upper'.union V₂.upper'⟩
      have hmid : (1 / 2 : ℝ) • W₁.charVec + (1 / 2 : ℝ) • W₂.charVec =
          (1 / 2 : ℝ) • V₁.charVec + (1 / 2 : ℝ) • V₂.charVec := funext fun p ↦ by
        by_cases h1 : p ∈ V₁ <;> by_cases h2 : p ∈ V₂ <;> simp [W₁, W₂, h1, h2]
      rcases eq_or_eq_of_midpoint_face (hFeq ▸ hFface) V₁.charVec_mem_orderPolytope
          V₂.charVec_mem_orderPolytope W₁.charVec_mem_extremePoints_orderPolytope
          W₂.charVec_mem_orderPolytope hmid with h | h
      · exact h12 fun p hp ↦ (show p ∈ W₁ from (UpperSet.charVec_injective h).symm ▸ hp).2
      · exact h21 fun p hp ↦ (show p ∈ W₁ from (UpperSet.charVec_injective h).symm ▸ hp).1
    obtain ⟨U₁, U₂, hss, hFeq'⟩ : ∃ U₁ U₂ : UpperSet P,
        (U₁ : Set P) ⊂ (U₂ : Set P) ∧
        F = convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ)) :=
      hnested.elim
        (fun h ↦ ⟨V₁, V₂, h.ssubset_of_ne (fun hc ↦ hVne (SetLike.coe_injective hc)), hFeq⟩)
        (fun h ↦ ⟨V₂, V₁, h.ssubset_of_ne (fun hc ↦ hVne (SetLike.coe_injective hc.symm)),
          by rw [hFeq, Set.pair_comm]⟩)
    refine ⟨U₁, U₂, hss, isCompConnected_iff_not_exists_partition.mpr
      ⟨Set.sdiff_nonempty.mpr hss.not_subset, ?_⟩, hFeq'⟩
    rintro ⟨D₁, D₂, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩, hdisj, hunion, hinc⟩
    have hD₁_sub : D₁ ⊆ (U₂ : Set P) \ (U₁ : Set P) := hunion ▸ Set.subset_union_left
    have hD₂_sub : D₂ ⊆ (U₂ : Set P) \ (U₁ : Set P) := hunion ▸ Set.subset_union_right
    have hupper_union : ∀ {S T : Set P}, S ∪ T = (U₂ : Set P) \ (U₁ : Set P) →
        (∀ x ∈ S, ∀ y ∈ T, ¬ x ≤ y) → IsUpperSet ((U₁ : Set P) ∪ S) := by
      intro S T hST hno x y hxy hx
      refine hx.elim (fun hx₁ ↦ Or.inl (U₁.upper hxy hx₁)) fun hxS ↦ ?_
      by_cases hy₁ : y ∈ U₁
      · exact Or.inl hy₁
      · exact (hST.symm ▸ ⟨U₂.upper hxy (hST ▸ Set.mem_union_left T hxS).1, hy₁⟩ :
          y ∈ S ∪ T).elim Or.inr (fun hyT ↦ False.elim (hno x hxS y hyT hxy))
    let W₁ : UpperSet P :=
      ⟨(U₁ : Set P) ∪ D₁, hupper_union hunion (fun a ha b hb ↦ (hinc a ha b hb).1)⟩
    let W₂ : UpperSet P :=
      ⟨(U₁ : Set P) ∪ D₂, hupper_union (Set.union_comm D₁ D₂ ▸ hunion)
        (fun b hb a ha ↦ (hinc a ha b hb).2)⟩
    have hmid : (1 / 2 : ℝ) • W₁.charVec + (1 / 2 : ℝ) • W₂.charVec =
        (1 / 2 : ℝ) • U₁.charVec + (1 / 2 : ℝ) • U₂.charVec := funext fun p ↦ by
      by_cases hp1 : p ∈ U₁
      · have hp2 : p ∈ U₂ := hss.subset hp1; simp [W₁, W₂, hp1, hp2]
      · by_cases hp2 : p ∈ U₂
        · rcases (hunion.symm ▸ ⟨hp2, hp1⟩ : p ∈ D₁ ∪ D₂) with h1 | h2
          · have h2 := Set.disjoint_left.mp hdisj h1; simp [W₁, W₂, hp1, hp2, h1, h2]
          · have h1 := Set.disjoint_right.mp hdisj h2; simp [W₁, W₂, hp1, hp2, h1, h2]
        · have h1 : p ∉ D₁ := fun h ↦ hp2 (hD₁_sub h).1
          have h2 : p ∉ D₂ := fun h ↦ hp2 (hD₂_sub h).1
          simp [W₁, W₂, hp1, hp2, h1, h2]
    rcases eq_or_eq_of_midpoint_face (hFeq' ▸ hFface) U₁.charVec_mem_orderPolytope
        U₂.charVec_mem_orderPolytope W₁.charVec_mem_extremePoints_orderPolytope
        W₂.charVec_mem_orderPolytope hmid with h | h
    · exact (hD₁_sub ha₁).2 ((UpperSet.charVec_injective h) ▸ Or.inr ha₁)
    · exact ((UpperSet.charVec_injective h).symm ▸ (hD₂_sub ha₂).1 : a₂ ∈ W₁).elim
        (hD₂_sub ha₂).2 (Set.disjoint_right.mp hdisj ha₂)
  · rintro ⟨U₁, U₂, hss, hconn, rfl⟩
    refine isEdge_convexHull_pair_of_extreme (isPolytope_orderPolytope P)
      (fun h ↦ hss.ne (congrArg SetLike.coe (UpperSet.charVec_injective h)))
      U₁.charVec_mem_orderPolytope U₂.charVec_mem_orderPolytope
      fun y hy z hz t _ _ a b ha hb hab hcomb ↦ ?_
    have hcoord : ∀ p, a * y p + b * z p = (1 - t) * U₁.charVec p + t * U₂.charVec p :=
      fun p ↦ congrFun hcomb p
    obtain ⟨d₀, hd₀⟩ := hconn.1
    have hy_const : ∀ p ∈ (U₂ : Set P) \ (U₁ : Set P), ∀ q ∈ (U₂ : Set P) \ (U₁ : Set P),
        p ≤ q → y p = y q := fun p hp q hq hpq ↦ by
      have h1 := hcoord p; have h2 := hcoord q; have := hy.2 hpq; have := hz.2 hpq
      simp only [UpperSet.charVec_apply_of_notMem hp.2, UpperSet.charVec_apply_of_mem hp.1,
        UpperSet.charVec_apply_of_notMem hq.2, UpperSet.charVec_apply_of_mem hq.1] at h1 h2
      nlinarith
    refine mem_convexHull_pair_iff.mpr ⟨y d₀, (hy.1 d₀).1, (hy.1 d₀).2, funext fun p ↦ ?_⟩
    by_cases hp1 : p ∈ U₁
    · have h1 := hcoord p; have hp2 : p ∈ U₂ := hss.subset hp1; have := hy.1 p; have := hz.1 p
      simp only [UpperSet.charVec_apply_of_mem hp1, UpperSet.charVec_apply_of_mem hp2] at h1
      simp [show y p = 1 by nlinarith, hp1, hp2]
    · by_cases hp2 : p ∈ U₂
      · simp [eq_on_of_isCompConnected hconn hy_const ⟨hp2, hp1⟩ hd₀, hp1, hp2]
      · have h0 := hcoord p; have := hy.1 p; have := hz.1 p
        simp only [UpperSet.charVec_apply_of_notMem hp1, UpperSet.charVec_apply_of_notMem hp2] at h0
        simp [show y p = 0 by nlinarith, hp1, hp2]

end OrderPolytopeEdges

/-! ### Edges of the chain polytope $\mathcal{C}(P)$ -/

section ChainPolytopeEdges

private lemma add_le_one_of_mem_chainPolytope {P : Type*} [PartialOrder P] {y : P → ℝ}
    (hy : y ∈ chainPolytope P) {p q : P} (hne : p ≠ q) (hcomp : p ≤ q ∨ q ≤ p) :
    y p + y q ≤ 1 := by
  classical
  have hchain : IsChain (· ≤ ·) (({p, q} : Finset P) : Set P) := fun a ha b hb _ ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact Or.inl le_rfl | exact hcomp | exact hcomp.symm
  simpa [Finset.sum_pair hne] using hy.2 ({p, q} : Finset P) hchain

variable {P : Type*} [PartialOrder P] [Finite P]

/-- Exact edge characterization of the chain polytope $\mathcal{C}(P)$: a subset `F ⊆ (P → ℝ)` is
an edge (`Convex.IsEdge (chainPolytope P) F`) if and only if there exist distinct antichains
`A₁ ≠ A₂` of `P` whose symmetric difference `symmDiff (A₁ : Set P) (A₂ : Set P)` is
comparability-connected and `F = convexHull ℝ {A₁.charVec, A₂.charVec}`. -/
public theorem isEdge_chainPolytope_iff {F : Set (P → ℝ)} :
    Convex.IsEdge (chainPolytope P) F ↔
      ∃ A₁ A₂ : Antichain P,
        A₁ ≠ A₂ ∧
        IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P)) ∧
        F = convexHull ℝ ({A₁.charVec, A₂.charVec} : Set (P → ℝ)) := by
  have := Fintype.ofFinite P
  constructor
  · intro hF
    obtain ⟨v₁, hv₁, v₂, hv₂, hvne, hFeq⟩ :=
      isEdge_eq_convexHull_pair (isPolytope_chainPolytope P) hF
    rw [extremePoints_chainPolytope] at hv₁ hv₂
    obtain ⟨A₁, rfl⟩ := hv₁; obtain ⟨A₂, rfl⟩ := hv₂
    have hAne : A₁ ≠ A₂ := fun h ↦ hvne (congrArg Antichain.charVec h)
    refine ⟨A₁, A₂, hAne, isCompConnected_iff_not_exists_partition.mpr
      ⟨Set.nonempty_iff_ne_empty.mpr fun hemp ↦
        hAne (SetLike.coe_injective (symmDiff_eq_bot.mp hemp)), ?_⟩, hFeq⟩
    rintro ⟨S₁, S₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hdisj, hunion, hinc⟩
    have hmk_anti : ∀ {T₁ T₂ : Set P}, (∀ a ∈ T₁, ∀ b ∈ T₂, ¬ a ≤ b ∧ ¬ b ≤ a) →
        IsAntichain (· ≤ ·)
          (((A₁ : Set P) ∩ (A₂ : Set P)) ∪ ((A₁ : Set P) ∩ T₁) ∪ ((A₂ : Set P) ∩ T₂)) := by
      rintro T₁ T₂ hno p ((⟨h1, h2⟩ | ⟨h1, h⟩) | ⟨h2, h⟩)
        q ((⟨h1', h2'⟩ | ⟨h1', h'⟩) | ⟨h2', h'⟩) hne hle <;>
        first
        | exact A₁.isAntichain ‹_› ‹_› hne hle | exact A₂.isAntichain ‹_› ‹_› hne hle
        | exact (hno _ ‹_› _ ‹_›).1 hle | exact (hno _ ‹_› _ ‹_›).2 hle
    let B₁ : Antichain P :=
      ⟨((A₁ : Set P) ∩ (A₂ : Set P)) ∪ ((A₁ : Set P) ∩ S₁) ∪ ((A₂ : Set P) ∩ S₂), hmk_anti hinc⟩
    let B₂ : Antichain P :=
      ⟨((A₁ : Set P) ∩ (A₂ : Set P)) ∪ ((A₁ : Set P) ∩ S₂) ∪ ((A₂ : Set P) ∩ S₁),
        hmk_anti (fun a ha b hb ↦ (hinc b hb a ha).symm)⟩
    have hmid : (1 / 2 : ℝ) • B₁.charVec + (1 / 2 : ℝ) • B₂.charVec =
        (1 / 2 : ℝ) • A₁.charVec + (1 / 2 : ℝ) • A₂.charVec := funext fun p ↦ by
      by_cases hp1 : p ∈ A₁ <;> by_cases hp2 : p ∈ A₂
      · simp [B₁, B₂, hp1, hp2]
      · rcases (hunion.symm ▸ Or.inl ⟨hp1, hp2⟩ : p ∈ S₁ ∪ S₂) with h1 | h2
        · have h2 := Set.disjoint_left.mp hdisj h1; simp [B₁, B₂, hp1, hp2, h1, h2]
        · have h1 := Set.disjoint_right.mp hdisj h2; simp [B₁, B₂, hp1, hp2, h1, h2]
      · rcases (hunion.symm ▸ Or.inr ⟨hp2, hp1⟩ : p ∈ S₁ ∪ S₂) with h1 | h2
        · have h2 := Set.disjoint_left.mp hdisj h1; simp [B₁, B₂, hp1, hp2, h1, h2]
        · have h1 := Set.disjoint_right.mp hdisj h2; simp [B₁, B₂, hp1, hp2, h1, h2]
      · simp [B₁, B₂, hp1, hp2]
    rcases eq_or_eq_of_midpoint_face (hFeq ▸ (Convex.isEdge_iff.mp hF).1)
        A₁.charVec_mem_chainPolytope A₂.charVec_mem_chainPolytope
        B₁.charVec_mem_extremePoints_chainPolytope B₂.charVec_mem_chainPolytope hmid with h | h
    · have hEq := Antichain.charVec_injective h
      rcases (hunion ▸ Set.mem_union_right S₁ hx₂ : x₂ ∈ symmDiff (A₁ : Set P) (A₂ : Set P)) with
          ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact (hEq.symm ▸ h1 : x₂ ∈ B₁).elim
          (fun h' ↦ h'.elim (fun h' ↦ h2 h'.2) (fun h' ↦ Set.disjoint_right.mp hdisj hx₂ h'.2))
          (fun h' ↦ h2 h'.1)
      · exact h1 (hEq ▸ (Or.inr ⟨h2, hx₂⟩ : x₂ ∈ B₁))
    · have hEq := Antichain.charVec_injective h
      rcases (hunion ▸ Set.mem_union_left S₂ hx₁ : x₁ ∈ symmDiff (A₁ : Set P) (A₂ : Set P)) with
          ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact h2 (hEq ▸ (Or.inl (Or.inr ⟨h1, hx₁⟩) : x₁ ∈ B₁))
      · exact (hEq.symm ▸ h2 : x₁ ∈ B₁).elim
          (fun h' ↦ h'.elim (fun h' ↦ h1 h'.1) (fun h' ↦ h1 h'.1))
          (fun h' ↦ Set.disjoint_left.mp hdisj hx₁ h'.2)
  · rintro ⟨A₁, A₂, hAne, hconn, rfl⟩
    classical
    refine isEdge_convexHull_pair_of_extreme (isPolytope_chainPolytope P)
      (fun h ↦ hAne (Antichain.charVec_injective h))
      A₁.charVec_mem_chainPolytope A₂.charVec_mem_chainPolytope
      fun y hy z hz t _ _ a b ha hb hab hcomb ↦ ?_
    have hcoord : ∀ p, a * y p + b * z p = (1 - t) * A₁.charVec p + t * A₂.charVec p :=
      fun p ↦ congrFun hcomb p
    have hy01 : ∀ p, 0 ≤ y p ∧ y p ≤ 1 := fun p ↦ chainPolytope_subset_unitCube P hy p (mem_univ p)
    have hz01 : ∀ p, 0 ≤ z p ∧ z p ≤ 1 := fun p ↦ chainPolytope_subset_unitCube P hz p (mem_univ p)
    let fy : P → ℝ := fun p ↦ if p ∈ (A₁ : Set P) then 1 - y p else y p
    have hfy_const : ∀ p ∈ symmDiff (A₁ : Set P) (A₂ : Set P),
        ∀ q ∈ symmDiff (A₁ : Set P) (A₂ : Set P), p ≤ q → fy p = fy q := fun p hp q hq hpq ↦ by
      by_cases hne : p = q
      · subst hne; rfl
      · have hpair : ∀ {u v : P}, u ∈ (A₁ : Set P) \ (A₂ : Set P) →
            v ∈ (A₂ : Set P) \ (A₁ : Set P) → (u ≤ v ∨ v ≤ u) → 1 - y u = y v := by
          intro u v hu hv hcv
          have huv : u ≠ v := fun h ↦ hu.2 (h ▸ hv.1)
          have := add_le_one_of_mem_chainPolytope hy huv hcv
          have := add_le_one_of_mem_chainPolytope hz huv hcv
          have h1 := hcoord u; have h2 := hcoord v
          simp only [Antichain.charVec_apply_of_mem hu.1, Antichain.charVec_apply_of_notMem hu.2,
            Antichain.charVec_apply_of_notMem hv.2, Antichain.charVec_apply_of_mem hv.1] at h1 h2
          nlinarith
        rcases hp with hp | hp <;> rcases hq with hq | hq
        · exact False.elim (A₁.isAntichain hp.1 hq.1 hne hpq)
        · dsimp only [fy]; rw [ite_eq_left hp.1, ite_eq_right hq.2]; exact hpair hp hq (Or.inl hpq)
        · dsimp only [fy]; rw [ite_eq_right hp.2, ite_eq_left hq.1]
          exact (hpair hq hp (Or.inr hpq)).symm
        · exact False.elim (A₂.isAntichain hp.1 hq.1 hne hpq)
    obtain ⟨c₀, hc₀⟩ := hconn.1
    have hfy_b : 0 ≤ fy c₀ ∧ fy c₀ ≤ 1 := by
      have := hy01 c₀; dsimp only [fy]; split_ifs <;> constructor <;> linarith
    refine mem_convexHull_pair_iff.mpr ⟨fy c₀, hfy_b.1, hfy_b.2, funext fun p ↦ ?_⟩
    by_cases hp1 : p ∈ A₁ <;> by_cases hp2 : p ∈ A₂
    · have h1 := hcoord p; have := hy01 p; have := hz01 p
      simp only [Antichain.charVec_apply_of_mem hp1, Antichain.charVec_apply_of_mem hp2] at h1
      simp [show y p = 1 by nlinarith, hp1, hp2]
    · have hfeq := eq_on_of_isCompConnected hconn hfy_const (Or.inl ⟨hp1, hp2⟩) hc₀
      dsimp only [fy] at hfeq; rw [ite_eq_left (show p ∈ (A₁ : Set P) from hp1)] at hfeq
      simp [hp1, hp2]; linarith
    · have hfeq := eq_on_of_isCompConnected hconn hfy_const (Or.inr ⟨hp2, hp1⟩) hc₀
      dsimp only [fy] at hfeq; rw [ite_eq_right (show p ∉ (A₁ : Set P) from hp1)] at hfeq
      simp [hp1, hp2]; linarith
    · have h0 := hcoord p; have := hy01 p; have := hz01 p
      simp only [Antichain.charVec_apply_of_notMem hp1, Antichain.charVec_apply_of_notMem hp2] at h0
      simp [show y p = 0 by nlinarith, hp1, hp2]

end ChainPolytopeEdges

/-! ### The Hibi–Li–Sahara–Shikama edge bijection -/

section HLSSHelpers

variable {P : Type*} [PartialOrder P]

private lemma upperSet_pair_unique_of_convexHull_eq {U₁ U₂ V₁ V₂ : UpperSet P}
    (hU : (U₁ : Set P) ⊂ (U₂ : Set P)) (hV : (V₁ : Set P) ⊂ (V₂ : Set P))
    (hF : Convex.IsEdge (orderPolytope P) (convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ))))
    (heq : convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({V₁.charVec, V₂.charVec} : Set (P → ℝ))) :
    U₁ = V₁ ∧ U₂ = V₂ :=
  (pair_eq_of_convexHull_eq UpperSet.charVec_injective (fun h ↦ hU.ne (congrArg SetLike.coe h))
    U₁.charVec_mem_extremePoints_orderPolytope U₂.charVec_mem_extremePoints_orderPolytope
    V₁.charVec_mem_extremePoints_orderPolytope V₂.charVec_mem_extremePoints_orderPolytope
    (Convex.isEdge_iff.mp hF).1 heq).elim id fun ⟨h1, h2⟩ ↦ by
      subst h1; subst h2; exact False.elim (hU.not_subset hV.subset)

private lemma antichain_pair_unique_of_convexHull_eq {A₁ A₂ B₁ B₂ : Antichain P}
    (hA : A₁ ≠ A₂)
    (hF : Convex.IsEdge (chainPolytope P) (convexHull ℝ ({A₁.charVec, A₂.charVec} : Set (P → ℝ))))
    (heq : convexHull ℝ ({A₁.charVec, A₂.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({B₁.charVec, B₂.charVec} : Set (P → ℝ))) :
    (A₁ = B₁ ∧ A₂ = B₂) ∨ (A₁ = B₂ ∧ A₂ = B₁) :=
  pair_eq_of_convexHull_eq Antichain.charVec_injective hA
    A₁.charVec_mem_extremePoints_chainPolytope A₂.charVec_mem_extremePoints_chainPolytope
    B₁.charVec_mem_extremePoints_chainPolytope B₂.charVec_mem_extremePoints_chainPolytope
    (Convex.isEdge_iff.mp hF).1 heq

private lemma incomparable_commonMin_sdiff {U₁ U₂ : UpperSet P}
    {b d : P} (hb1 : b ∈ U₁.minimalAntichain) (hb2 : b ∈ U₂.minimalAntichain)
    (hd : d ∈ (U₂ : Set P) \ (U₁ : Set P)) : ¬ b ≤ d ∧ ¬ d ≤ b :=
  ⟨fun hbd ↦ hd.2 (U₁.upper hbd hb1.1), fun hdb ↦
    hd.2 ((le_antisymm hdb (hb2.2 hd.1 hdb)) ▸ hb1.1)⟩

private lemma isAntichain_union_commonMin {U₁ U₂ : UpperSet P} {S : Set P}
    (hS : S ⊆ (U₂ : Set P) \ (U₁ : Set P)) (hSA : IsAntichain (· ≤ ·) S) :
    IsAntichain (· ≤ ·)
      (((U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)) ∪ S) := by
  intro p hp q hq hne hle
  rcases hp with hpB | hpS <;> rcases hq with hqB | hqS
  · exact U₁.minimalAntichain.isAntichain hpB.1 hqB.1 hne hle
  · exact (incomparable_commonMin_sdiff hpB.1 hpB.2 (hS hqS)).1 hle
  · exact (incomparable_commonMin_sdiff hqB.1 hqB.2 (hS hpS)).2 hle
  · exact hSA hpS hqS hne hle

private lemma disjoint_min_max_of_isCompConnected_nontrivial {D : Set P}
    (hconn : IsCompConnected D) (hnt : D.Nontrivial) :
    Disjoint {x : P | Minimal (· ∈ D) x} {x : P | Maximal (· ∈ D) x} :=
  Set.disjoint_left.mpr fun _ hxmin hxmax ↦ by
    obtain ⟨w, hwD, hwx, hcomp⟩ := exists_ne_comp_of_isCompConnected hconn hnt hxmin.1
    exact hwx (hcomp.elim (fun h ↦ le_antisymm (hxmax.2 hwD h) h)
      (fun h ↦ le_antisymm h (hxmin.2 hwD h)))

private lemma symmDiff_antichains_bipartite_directed {A₁ A₂ : Antichain P}
    (hconn : IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P))) :
    (∀ p ∈ (A₁ : Set P) \ (A₂ : Set P), ∀ q ∈ (A₂ : Set P) \ (A₁ : Set P), ¬ q ≤ p) ∨
    (∀ p ∈ (A₁ : Set P) \ (A₂ : Set P), ∀ q ∈ (A₂ : Set P) \ (A₁ : Set P), ¬ p ≤ q) := by
  set C := symmDiff (A₁ : Set P) (A₂ : Set P)
  set X := (A₁ : Set P) \ (A₂ : Set P); set Y := (A₂ : Set P) \ (A₁ : Set P)
  by_contra hboth; push Not at hboth
  obtain ⟨⟨p₀, hp₀X, q₀, hq₀Y, hq₀p₀⟩, ⟨p₁, hp₁X, q₁, hq₁Y, hp₁q₁⟩⟩ := hboth
  have hXY : Disjoint X Y := Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 hy.1
  have hp₁_lt : p₁ < q₁ := lt_of_le_of_ne hp₁q₁ fun h ↦ hp₁X.2 (h ▸ hq₁Y.1)
  have hq₀_lt : q₀ < p₀ := lt_of_le_of_ne hq₀p₀ fun h ↦ hq₀Y.2 (h ▸ hp₀X.1)
  let S₁ : Set P := {z ∈ C | (z ∈ X ∧ ∃ y ∈ Y, z < y) ∨ (z ∈ Y ∧ ∃ x ∈ X, x < z)}
  let S₂ : Set P := {z ∈ C | (z ∈ X ∧ ∃ y ∈ Y, y < z) ∨ (z ∈ Y ∧ ∃ x ∈ X, z < x)}
  have hS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ hz1 hz2 ↦ by
    rcases hz1.2 with ⟨hzX, _, hyY, hzy⟩ | ⟨hzY, _, hxX, hxz⟩ <;>
      rcases hz2.2 with ⟨hzX', _, hy'Y, hy'z⟩ | ⟨hzY', _, hx'X, hzx'⟩
    · exact A₂.isAntichain.not_lt hy'Y.1 hyY.1 (hy'z.trans hzy)
    · exact Set.disjoint_left.mp hXY hzX hzY'
    · exact Set.disjoint_left.mp hXY hzX' hzY
    · exact A₁.isAntichain.not_lt hxX.1 hx'X.1 (hxz.trans hzx')
  refine (isCompConnected_iff_not_exists_partition.mp hconn).2
    ⟨S₁, S₂, ⟨p₁, Or.inl hp₁X, Or.inl ⟨hp₁X, q₁, hq₁Y, hp₁_lt⟩⟩,
      ⟨p₀, Or.inl hp₀X, Or.inl ⟨hp₀X, q₀, hq₀Y, hq₀_lt⟩⟩, hS, ?_, ?_⟩
  · refine Set.Subset.antisymm (Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) fun z hzC ↦ ?_
    obtain ⟨w, hwC, hwz, hcomp⟩ := exists_ne_comp_of_isCompConnected hconn
      ⟨p₁, Or.inl hp₁X, q₁, Or.inr hq₁Y, hp₁_lt.ne⟩ hzC
    rcases hzC with hzX | hzY <;> rcases hwC with hwX | hwY
    · exact False.elim (hcomp.elim (A₁.isAntichain hzX.1 hwX.1 hwz.symm)
        (A₁.isAntichain hwX.1 hzX.1 hwz))
    · exact hcomp.elim
        (fun h ↦ Or.inl ⟨Or.inl hzX, Or.inl ⟨hzX, w, hwY, lt_of_le_of_ne h hwz.symm⟩⟩)
        (fun h ↦ Or.inr ⟨Or.inl hzX, Or.inl ⟨hzX, w, hwY, lt_of_le_of_ne h hwz⟩⟩)
    · exact hcomp.elim
        (fun h ↦ Or.inr ⟨Or.inr hzY, Or.inr ⟨hzY, w, hwX, lt_of_le_of_ne h hwz.symm⟩⟩)
        (fun h ↦ Or.inl ⟨Or.inr hzY, Or.inr ⟨hzY, w, hwX, lt_of_le_of_ne h hwz⟩⟩)
    · exact False.elim (hcomp.elim (A₂.isAntichain hzY.1 hwY.1 hwz.symm)
        (A₂.isAntichain hwY.1 hzY.1 hwz))
  · intro a ha b hb
    have hne : a ≠ b := fun h ↦ Set.disjoint_left.mp hS ha (h ▸ hb)
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩ <;>
      rcases ha.1 with h1 | h1 <;> rcases hb.1 with h2 | h2 <;>
      first
      | exact A₁.isAntichain h1.1 h2.1 hne hle | exact A₂.isAntichain h1.1 h2.1 hne hle
      | exact A₁.isAntichain h2.1 h1.1 hne.symm hle | exact A₂.isAntichain h2.1 h1.1 hne.symm hle
      | exact Set.disjoint_left.mp hS ⟨Or.inr h2, Or.inr ⟨h2, a, h1, lt_of_le_of_ne hle hne⟩⟩ hb
      | exact Set.disjoint_left.mp hS ha ⟨Or.inr h1, Or.inr ⟨h1, b, h2, lt_of_le_of_ne hle hne⟩⟩
      | exact Set.disjoint_left.mp hS ha
          ⟨Or.inl h1, Or.inl ⟨h1, b, h2, lt_of_le_of_ne hle hne.symm⟩⟩
      | exact Set.disjoint_left.mp hS
          ⟨Or.inl h2, Or.inl ⟨h2, a, h1, lt_of_le_of_ne hle hne.symm⟩⟩ hb

private lemma antichain_pair_eq_min_max {A₁ A₂ : Antichain P}
    (hconn : IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P)))
    (hnt : (symmDiff (A₁ : Set P) (A₂ : Set P)).Nontrivial) :
    let B : Set P := (A₁ : Set P) ∩ (A₂ : Set P)
    let C : Set P := symmDiff (A₁ : Set P) (A₂ : Set P)
    ((A₁ : Set P) = B ∪ {x : P | Minimal (· ∈ C) x} ∧
     (A₂ : Set P) = B ∪ {x : P | Maximal (· ∈ C) x}) ∨
    ((A₁ : Set P) = B ∪ {x : P | Maximal (· ∈ C) x} ∧
     (A₂ : Set P) = B ∪ {x : P | Minimal (· ∈ C) x}) := by
  have haux : ∀ (U V : Antichain P),
      IsCompConnected (symmDiff (U : Set P) (V : Set P)) →
      (symmDiff (U : Set P) (V : Set P)).Nontrivial →
      (∀ p ∈ (U : Set P) \ (V : Set P), ∀ q ∈ (V : Set P) \ (U : Set P), ¬ q ≤ p) →
      {x : P | Minimal (· ∈ symmDiff (U : Set P) (V : Set P)) x} = (U : Set P) \ (V : Set P) ∧
      {x : P | Maximal (· ∈ symmDiff (U : Set P) (V : Set P)) x} = (V : Set P) \ (U : Set P) := by
    intro U V hc hn hUV
    refine ⟨Set.ext fun x ↦ ?_, Set.ext fun x ↦ ?_⟩ <;> simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
    · refine ⟨fun hx ↦ hx.1.elim id fun h2 ↦ False.elim ?_,
        fun h ↦ ⟨Or.inl h, fun z hz hzx ↦ hz.elim (fun h1 ↦ (U.eq h1.1 h.1 hzx).ge)
          (fun h2 ↦ False.elim (hUV x h z h2 hzx))⟩⟩
      obtain ⟨w, hwU | hwV, hwx, hcomp⟩ := exists_ne_comp_of_isCompConnected hc hn (Or.inr h2)
      · have hle := hcomp.elim (fun h ↦ False.elim (hUV w hwU x h2 h)) id
        exact hwx (le_antisymm hle (hx.2 (Or.inl hwU) hle))
      · exact hcomp.elim (V.isAntichain h2.1 hwV.1 hwx.symm) (V.isAntichain hwV.1 h2.1 hwx)
    · refine ⟨fun hx ↦ hx.1.elim (fun h1 ↦ False.elim ?_) id,
        fun h ↦ ⟨Or.inr h, fun z hz hxz ↦ hz.elim
          (fun h1 ↦ False.elim (hUV z h1 x h hxz)) (fun h2 ↦ (V.eq h.1 h2.1 hxz).ge)⟩⟩
      obtain ⟨w, hwU | hwV, hwx, hcomp⟩ := exists_ne_comp_of_isCompConnected hc hn (Or.inl h1)
      · exact hcomp.elim (U.isAntichain h1.1 hwU.1 hwx.symm) (U.isAntichain hwU.1 h1.1 hwx)
      · have hle := hcomp.elim id (fun h ↦ False.elim (hUV x h1 w hwV h))
        exact hwx (le_antisymm (hx.2 (Or.inr hwV) hle) hle)
  rcases symmDiff_antichains_bipartite_directed hconn with hXY | hYX
  · obtain ⟨hmin, hmax⟩ := haux A₁ A₂ hconn hnt hXY
    exact Or.inl ⟨by rw [hmin]; exact (Set.inter_union_sdiff _ _).symm,
      by rw [hmax, Set.inter_comm (A₁ : Set P)]; exact (Set.inter_union_sdiff _ _).symm⟩
  · have hcomm : symmDiff (A₂ : Set P) (A₁ : Set P) = symmDiff (A₁ : Set P) (A₂ : Set P) :=
      symmDiff_comm _ _
    obtain ⟨hmin, hmax⟩ := haux A₂ A₁ (hcomm.symm ▸ hconn) (hcomm.symm ▸ hnt)
      (fun _ hp _ hq ↦ hYX _ hq _ hp)
    rw [hcomm] at hmin hmax
    exact Or.inr ⟨by rw [hmax]; exact (Set.inter_union_sdiff _ _).symm,
      by rw [hmin, Set.inter_comm (A₁ : Set P)]; exact (Set.inter_union_sdiff _ _).symm⟩

private noncomputable def hlssIntervalClosure (C : Set P) : Set P := by
  classical
  exact if C.Subsingleton then C
    else {z : P | ∃ x, Minimal (· ∈ C) x ∧ ∃ y, Maximal (· ∈ C) y ∧ x ≤ z ∧ z ≤ y}

section FiniteHelpers

variable [Finite P]

private lemma isCompConnected_min_union_max {D : Set P} (hconn : IsCompConnected D) :
    IsCompConnected ({x : P | Minimal (· ∈ D) x} ∪ {x : P | Maximal (· ∈ D) x}) := by
  let S : Set P := {x : P | Minimal (· ∈ D) x} ∪ {x : P | Maximal (· ∈ D) x}
  let R : P → P → Prop := fun a b ↦ a ∈ S ∧ b ∈ S ∧ (a ≤ b ∨ b ≤ a)
  obtain ⟨d₀, hd₀⟩ := hconn.1
  obtain ⟨m₀, _, hm₀⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) d₀ hd₀
  have hS_sub : S ⊆ D := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)
  have hstep_D : ∀ a ∈ D, ∀ b ∈ D, a ≤ b →
      ∀ u ∈ S, (u ≤ a ∨ a ≤ u) → ∀ v ∈ S, (v ≤ b ∨ b ≤ v) → Relation.ReflTransGen R u v := by
    intro a ha b hb hab u hu hua v hv hvb
    obtain ⟨ma, hma_le, hma⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) a ha
    obtain ⟨Mb, hb_le_Mb, hMb⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ D) b hb
    have hu_ma : Relation.ReflTransGen R u ma := hua.elim
      (fun h ↦ let ⟨Ma, hle, hMa⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ D) a ha
        (Relation.ReflTransGen.single ⟨hu, Or.inr hMa, Or.inl (h.trans hle)⟩).trans
          (.single ⟨Or.inr hMa, Or.inl hma, Or.inr (hma_le.trans hle)⟩))
      (fun h ↦ .single ⟨hu, Or.inl hma, Or.inr (hma_le.trans h)⟩)
    have hMb_v : Relation.ReflTransGen R Mb v := hvb.elim
      (fun h ↦ .single ⟨Or.inr hMb, hv, Or.inr (h.trans hb_le_Mb)⟩)
      (fun h ↦ let ⟨mb, hle, hmb⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) b hb
        (Relation.ReflTransGen.single ⟨Or.inr hMb, Or.inl hmb, Or.inr (hle.trans hb_le_Mb)⟩).trans
          (.single ⟨Or.inl hmb, hv, Or.inl (hle.trans h)⟩))
    exact (hu_ma.trans (.single
      ⟨Or.inl hma, Or.inr hMb, Or.inl (hma_le.trans (hab.trans hb_le_Mb))⟩)).trans hMb_v
  refine ⟨⟨m₀, Or.inl hm₀⟩, fun x hx y hy ↦ ?_⟩
  suffices ∀ a b,
      Relation.ReflTransGen (fun u v : P ↦ u ∈ D ∧ v ∈ D ∧ (u ≤ v ∨ v ≤ u)) a b →
      a ∈ D → ∀ u ∈ S, (u ≤ a ∨ a ≤ u) → ∀ v ∈ S, (v ≤ b ∨ b ≤ v) →
        Relation.ReflTransGen R u v from
    this x y (hconn.2 x (hS_sub hx) y (hS_sub hy)) (hS_sub hx)
      x hx (Or.inl le_rfl) y hy (Or.inl le_rfl)
  intro a b h haD; induction h with
  | refl => exact hstep_D a haD a haD le_rfl
  | @tail c d _ hcd ih =>
    intro u hu hua v hv hvd
    obtain ⟨mc, hmc_le, hmc⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) c hcd.1
    exact (ih u hu hua mc (Or.inl hmc) (Or.inl hmc_le)).trans (hcd.2.2.elim
      (fun hle ↦ hstep_D c hcd.1 d hcd.2.1 hle mc (Or.inl hmc) (Or.inl hmc_le) v hv hvd)
      (fun hge ↦ reflTransGen_comp_symm
        (hstep_D d hcd.2.1 c hcd.1 hge v hv hvd mc (Or.inl hmc) (Or.inl hmc_le))))

private lemma upperSet_eq_reconstructed {U₁ U₂ : UpperSet P} (hss : (U₁ : Set P) ⊂ (U₂ : Set P)) :
    (U₁ : Set P) =
      {w : P |
        (∃ b ∈ (U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P), b ≤ w) ∨
        (w ∉ (U₂ : Set P) \ (U₁ : Set P) ∧ ∃ d ∈ (U₂ : Set P) \ (U₁ : Set P), d < w)} := by
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff, not_and, not_not]
  refine ⟨fun hw1 ↦ ?_, fun h ↦ h.elim (fun ⟨_, ⟨hb1, _⟩, hbw⟩ ↦ U₁.upper hbw hb1.1)
    (fun ⟨himp, _, ⟨hd2, _⟩, hdw⟩ ↦ himp (U₂.upper hdw.le hd2))⟩
  obtain ⟨m, hmw, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U₂) w (hss.subset hw1)
  by_cases hm1 : m ∈ U₁
  · exact Or.inl ⟨m, ⟨⟨hm1, fun y hy1 hym ↦ hm.2 (hss.subset hy1) hym⟩, hm⟩, hmw⟩
  · exact Or.inr ⟨fun _ ↦ hw1, m, ⟨hm.1, hm1⟩, lt_of_le_of_ne hmw (fun h ↦ hm1 (h ▸ hw1))⟩

private lemma sdiff_upperSet_eq_intervalClosure {U₁ U₂ : UpperSet P} :
    ((U₂ : Set P) \ (U₁ : Set P)) =
      {z : P | ∃ x, Minimal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) x ∧
        ∃ y, Maximal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) y ∧ x ≤ z ∧ z ≤ y} := by
  ext z; simp only [Set.mem_ofPred_eq]
  exact ⟨fun hz ↦ let ⟨x, hxz, hx⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ _) z hz
      let ⟨y, hzy, hy⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ _) z hz
      ⟨x, hx, y, hy, hxz, hzy⟩,
    fun ⟨_, hx, _, hy, hxz, hzy⟩ ↦ ⟨U₂.upper hxz hx.1.1, fun hz1 ↦ hy.1.2 (U₁.upper hzy hz1)⟩⟩

end FiniteHelpers

private noncomputable def hlssForwardPair (U₁ U₂ : UpperSet P) : Antichain P × Antichain P := by
  classical
  let B : Set P := (U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)
  let D : Set P := (U₂ : Set P) \ (U₁ : Set P)
  exact if hsub : D.Subsingleton then
    (⟨B, fun _ hp _ hq ↦ U₁.minimalAntichain.isAntichain hp.1 hq.1⟩,
     ⟨B ∪ D, isAntichain_union_commonMin Set.Subset.rfl (fun _ hp _ hq hne _ ↦ hne (hsub hp hq))⟩)
  else
    (⟨B ∪ {x : P | Minimal (· ∈ D) x},
       isAntichain_union_commonMin (fun _ h ↦ h.1) (setOfPred_minimal_antichain _)⟩,
     ⟨B ∪ {x : P | Maximal (· ∈ D) x},
       isAntichain_union_commonMin (fun _ h ↦ h.1) (setOfPred_maximal_antichain _)⟩)

private noncomputable def hlssBackwardPair (A₁ A₂ : Antichain P) : UpperSet P × UpperSet P :=
  let B : Set P := (A₁ : Set P) ∩ (A₂ : Set P)
  let D : Set P := hlssIntervalClosure (symmDiff (A₁ : Set P) (A₂ : Set P))
  have hD_ord : D.OrdConnected := by
    classical
    dsimp only [D, hlssIntervalClosure]; split_ifs with hsub
    · exact ⟨fun _ hx _ hy _ hz ↦ by obtain rfl := hsub hx hy; exact (le_antisymm hz.2 hz.1) ▸ hx⟩
    · exact ⟨fun _ ⟨x, hx, _, _, hxa, _⟩ _ ⟨_, _, y, hy, _, hby⟩ _ hz ↦
        ⟨x, hx, y, hy, hxa.trans hz.1, hz.2.trans hby⟩⟩
  let U₁_set : Set P := {w : P | (∃ b ∈ B, b ≤ w) ∨ (w ∉ D ∧ ∃ d ∈ D, d < w)}
  have hU₁_upper : IsUpperSet U₁_set := fun _ _ hwz hw ↦ hw.elim
    (fun ⟨b, hb, hbw⟩ ↦ Or.inl ⟨b, hb, hbw.trans hwz⟩)
    (fun ⟨hwD, d, hdD, hdw⟩ ↦
      Or.inr ⟨fun hzD ↦ hwD (hD_ord.out hdD hzD ⟨hdw.le, hwz⟩), d, hdD, lt_of_lt_of_le hdw hwz⟩)
  have hU₂_upper : IsUpperSet (U₁_set ∪ D) := fun w z hwz hw ↦ hw.elim
    (fun hw1 ↦ Or.inl (hU₁_upper hwz hw1))
    (fun hwD ↦ by
      classical
      exact if hzD : z ∈ D then Or.inr hzD
        else Or.inl (Or.inr ⟨hzD, w, hwD, lt_of_le_of_ne hwz fun h ↦ hzD (h ▸ hwD)⟩))
  (⟨U₁_set, hU₁_upper⟩, ⟨U₁_set ∪ D, hU₂_upper⟩)

private lemma hlssForwardPair_coe_of_subsingleton {U₁ U₂ : UpperSet P}
    (hsub : ((U₂ : Set P) \ (U₁ : Set P)).Subsingleton) :
    ((hlssForwardPair U₁ U₂).1 : Set P) =
      (U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P) ∧
    ((hlssForwardPair U₁ U₂).2 : Set P) =
      ((U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)) ∪
        ((U₂ : Set P) \ (U₁ : Set P)) := by
  classical constructor <;> (dsimp only [hlssForwardPair]; rw [dite_eq_left hsub]; rfl)

private lemma hlssForwardPair_coe_of_not_subsingleton {U₁ U₂ : UpperSet P}
    (hnsub : ¬ ((U₂ : Set P) \ (U₁ : Set P)).Subsingleton) :
    ((hlssForwardPair U₁ U₂).1 : Set P) =
      ((U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)) ∪
        {x : P | Minimal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) x} ∧
    ((hlssForwardPair U₁ U₂).2 : Set P) =
      ((U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)) ∪
        {x : P | Maximal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) x} := by
  classical constructor <;> (dsimp only [hlssForwardPair]; rw [dite_eq_right hnsub]; rfl)

private lemma hlssForwardPair_spec [Finite P] {U₁ U₂ : UpperSet P}
    (hconn : IsCompConnected ((U₂ : Set P) \ (U₁ : Set P))) :
    (hlssForwardPair U₁ U₂).1 ≠ (hlssForwardPair U₁ U₂).2 ∧
    IsCompConnected (symmDiff ((hlssForwardPair U₁ U₂).1 : Set P)
      ((hlssForwardPair U₁ U₂).2 : Set P)) ∧
    (((hlssForwardPair U₁ U₂).1 : Set P) ∩ ((hlssForwardPair U₁ U₂).2 : Set P) =
      (U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)) ∧
    (((U₂ : Set P) \ (U₁ : Set P)).Subsingleton →
      symmDiff ((hlssForwardPair U₁ U₂).1 : Set P) ((hlssForwardPair U₁ U₂).2 : Set P) =
        (U₂ : Set P) \ (U₁ : Set P)) ∧
    (((U₂ : Set P) \ (U₁ : Set P)).Nontrivial →
      symmDiff ((hlssForwardPair U₁ U₂).1 : Set P) ((hlssForwardPair U₁ U₂).2 : Set P) =
        {x : P | Minimal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) x} ∪
        {x : P | Maximal (· ∈ (U₂ : Set P) \ (U₁ : Set P)) x}) := by
  set B := (U₁.minimalAntichain : Set P) ∩ (U₂.minimalAntichain : Set P)
  set D := (U₂ : Set P) \ (U₁ : Set P)
  have hBD : Disjoint B D := Set.disjoint_left.mpr fun _ hpB hpD ↦ hpD.2 hpB.1.1
  by_cases hsub : D.Subsingleton
  · obtain ⟨h1, h2⟩ := hlssForwardPair_coe_of_subsingleton hsub
    have hsymm : symmDiff B (B ∪ D) = D := Set.ext fun _ ↦ by
      simp only [Set.mem_symmDiff, Set.mem_union]
      exact ⟨fun h ↦ h.elim (fun ⟨hp, hn⟩ ↦ absurd (Or.inl hp) hn)
          (fun ⟨h', hn⟩ ↦ h'.elim (fun hp ↦ absurd hp hn) id),
        fun hp ↦ Or.inr ⟨Or.inr hp, Set.disjoint_right.mp hBD hp⟩⟩
    refine ⟨fun heq ↦ ?_, by rw [h1, h2, hsymm]; exact hconn,
      by rw [h1, h2]; exact Set.inter_eq_left.mpr Set.subset_union_left,
      fun _ ↦ by rw [h1, h2, hsymm], fun hnt ↦ False.elim (hsub.not_nontrivial hnt)⟩
    obtain ⟨d, hd⟩ := hconn.1
    have hcoe : B = B ∪ D := h1.symm.trans ((congrArg SetLike.coe heq).trans h2)
    exact Set.disjoint_right.mp hBD hd (hcoe.symm ▸ Or.inr hd)
  · have hnt : D.Nontrivial := Set.not_subsingleton_iff.mp hsub
    have hdisj := disjoint_min_max_of_isCompConnected_nontrivial hconn hnt
    set M₁ := {x : P | Minimal (· ∈ D) x}; set M₂ := {x : P | Maximal (· ∈ D) x}
    obtain ⟨h1, h2⟩ := hlssForwardPair_coe_of_not_subsingleton hsub
    have hBM₁ : Disjoint B M₁ := hBD.mono_right (fun _ h ↦ h.1)
    have hBM₂ : Disjoint B M₂ := hBD.mono_right (fun _ h ↦ h.1)
    have hsymm : symmDiff (B ∪ M₁) (B ∪ M₂) = M₁ ∪ M₂ := Set.ext fun _ ↦ by
      simp only [Set.mem_symmDiff, Set.mem_union]
      exact ⟨fun h ↦ h.elim (fun ⟨h', hn⟩ ↦ h'.elim (fun hb ↦ absurd (Or.inl hb) hn) Or.inl)
          (fun ⟨h', hn⟩ ↦ h'.elim (fun hb ↦ absurd (Or.inl hb) hn) Or.inr),
        fun h ↦ h.elim
          (fun hp ↦ Or.inl ⟨Or.inr hp, fun h' ↦ h'.elim (Set.disjoint_right.mp hBM₁ hp)
            (Set.disjoint_left.mp hdisj hp)⟩)
          (fun hp ↦ Or.inr ⟨Or.inr hp, fun h' ↦ h'.elim (Set.disjoint_right.mp hBM₂ hp)
            (Set.disjoint_right.mp hdisj hp)⟩)⟩
    have hinter : (B ∪ M₁) ∩ (B ∪ M₂) = B := Set.ext fun _ ↦ by
      simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hp1 ↦ h2.elim id fun hp2 ↦
          False.elim (Set.disjoint_left.mp hdisj hp1 hp2), fun hb ↦ ⟨Or.inl hb, Or.inl hb⟩⟩
    refine ⟨fun heq ↦ ?_, by rw [h1, h2, hsymm]; exact isCompConnected_min_union_max hconn,
      by rw [h1, h2, hinter], fun hs ↦ False.elim (hsub hs), fun _ ↦ by rw [h1, h2, hsymm]⟩
    obtain ⟨d, hd⟩ := hconn.1
    obtain ⟨m, _, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) d hd
    exact ((h1.symm.trans ((congrArg SetLike.coe heq).trans h2)) ▸ Or.inr hm : m ∈ B ∪ M₂).elim
      (Set.disjoint_right.mp hBM₁ hm) (Set.disjoint_left.mp hdisj hm)

private lemma hlssBackwardPair_spec {A₁ A₂ : Antichain P}
    (hconn : IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P))) :
    let C : Set P := symmDiff (A₁ : Set P) (A₂ : Set P)
    let D : Set P := hlssIntervalClosure C
    ((hlssBackwardPair A₁ A₂).1 : Set P) ⊂ ((hlssBackwardPair A₁ A₂).2 : Set P) ∧
    ((hlssBackwardPair A₁ A₂).2 : Set P) \ ((hlssBackwardPair A₁ A₂).1 : Set P) = D ∧
    IsCompConnected D ∧
    (((hlssBackwardPair A₁ A₂).1.minimalAntichain : Set P) ∩
      ((hlssBackwardPair A₁ A₂).2.minimalAntichain : Set P) = (A₁ : Set P) ∩ (A₂ : Set P)) ∧
    (C.Subsingleton → D = C) ∧
    (C.Nontrivial → D.Nontrivial ∧
      {x : P | Minimal (· ∈ D) x} = {x : P | Minimal (· ∈ C) x} ∧
      {x : P | Maximal (· ∈ D) x} = {x : P | Maximal (· ∈ C) x}) := by
  classical
  set B := (A₁ : Set P) ∩ (A₂ : Set P); set C := symmDiff (A₁ : Set P) (A₂ : Set P)
  set D := hlssIntervalClosure C
  have hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ b ≤ c ∧ ¬ c ≤ b := fun b hb c hc ↦ hc.elim
    (fun ⟨h1, h2⟩ ↦ let hne : b ≠ c := fun h ↦ h2 (h ▸ hb.2)
      ⟨A₁.isAntichain hb.1 h1 hne, A₁.isAntichain h1 hb.1 hne.symm⟩)
    (fun ⟨h2, h1⟩ ↦ let hne : b ≠ c := fun h ↦ h1 (h ▸ hb.1)
      ⟨A₂.isAntichain hb.2 h2 hne, A₂.isAntichain h2 hb.2 hne.symm⟩)
  have hBD : ∀ b ∈ B, ∀ d ∈ D, ¬ b ≤ d ∧ ¬ d ≤ b := fun b hb d hd ↦ by
    dsimp only [D, hlssIntervalClosure] at hd; split_ifs at hd with hsub
    · exact hBC b hb d hd
    · obtain ⟨x, hx, y, hy, hxd, hdy⟩ := hd
      exact ⟨fun h ↦ (hBC b hb y hy.1).1 (h.trans hdy), fun h ↦ (hBC b hb x hx.1).2 (hxd.trans h)⟩
  have hC_sub_D : C ⊆ D := fun c hc ↦ by
    dsimp only [D, hlssIntervalClosure]; split_ifs with hsub
    · exact hc
    · have hnt : C.Nontrivial := Set.not_subsingleton_iff.mp hsub
      obtain ⟨w, hwC, hwc, hcomp⟩ := exists_ne_comp_of_isCompConnected hconn hnt hc
      have hC_mm : ∀ z ∈ C, Minimal (· ∈ C) z ∨ Maximal (· ∈ C) z := fun z hz ↦ by
        rcases antichain_pair_eq_min_max hconn hnt with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rcases hz with ⟨hA, hn⟩ | ⟨hA, hn⟩
        · exact Or.inl ((h1 ▸ hA).elim (fun h ↦ absurd h.2 hn) id)
        · exact Or.inr ((h2 ▸ hA).elim (fun h ↦ absurd h.1 hn) id)
        · exact Or.inr ((h1 ▸ hA).elim (fun h ↦ absurd h.2 hn) id)
        · exact Or.inl ((h2 ▸ hA).elim (fun h ↦ absurd h.1 hn) id)
      rcases hC_mm c hc with hcm | hcM <;> rcases hC_mm w hwC with hwm | hwM
      · exact False.elim (hwc (hcomp.elim (fun h ↦ le_antisymm (hwm.2 hc h) h)
          (fun h ↦ le_antisymm h (hcm.2 hwC h))))
      · exact ⟨c, hcm, w, hwM, le_rfl,
          hcomp.elim id fun h ↦ False.elim (hwc (le_antisymm h (hcm.2 hwC h)))⟩
      · exact ⟨w, hwm, c, hcM,
          hcomp.elim (fun h ↦ False.elim (hwc (le_antisymm (hcM.2 hwC h) h))) id, le_rfl⟩
      · exact False.elim (hwc (hcomp.elim (fun h ↦ le_antisymm (hcM.2 hwC h) h)
          (fun h ↦ le_antisymm h (hwM.2 hc h))))
  have hD_conn : IsCompConnected D := by
    obtain ⟨c₀, hc₀⟩ := hconn.1
    refine ⟨⟨c₀, hC_sub_D hc₀⟩, fun x hx y hy ↦ ?_⟩
    have hlift : ∀ {u v},
        Relation.ReflTransGen (fun a b : P ↦ a ∈ C ∧ b ∈ C ∧ (a ≤ b ∨ b ≤ a)) u v →
        Relation.ReflTransGen (fun a b : P ↦ a ∈ D ∧ b ∈ D ∧ (a ≤ b ∨ b ≤ a)) u v := fun h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨hC_sub_D hs.1, hC_sub_D hs.2.1, hs.2.2⟩
    have htoC : ∀ z ∈ D, ∃ c ∈ C, z ≤ c ∨ c ≤ z := fun z hz ↦ by
      dsimp only [D, hlssIntervalClosure] at hz; split_ifs at hz with hsub
      · exact ⟨z, hz, Or.inl le_rfl⟩
      · obtain ⟨x₀, hx₀, _, _, hx₀z, _⟩ := hz; exact ⟨x₀, hx₀.1, Or.inr hx₀z⟩
    obtain ⟨cx, hcx, hxcx⟩ := htoC x hx; obtain ⟨cy, hcy, hycy⟩ := htoC y hy
    exact (Relation.ReflTransGen.single ⟨hx, hC_sub_D hcx, hxcx⟩).trans
      ((hlift (hconn.2 cx hcx cy hcy)).trans (.single ⟨hC_sub_D hcy, hy, hycy.symm⟩))
  set U₁_set : Set P := {w : P | (∃ b ∈ B, b ≤ w) ∨ (w ∉ D ∧ ∃ d ∈ D, d < w)}
  have hU₁D : Disjoint U₁_set D := Set.disjoint_left.mpr fun d hd1 hdD ↦
    hd1.elim (fun ⟨b, hbB, hbd⟩ ↦ (hBD b hbB d hdD).1 hbd) (fun ⟨h, _⟩ ↦ h hdD)
  have hmin_inter :
      {x : P | Minimal (· ∈ U₁_set) x} ∩ {x : P | Minimal (· ∈ U₁_set ∪ D) x} = B := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hx1, hx2⟩ ↦ hx1.1.elim
        (fun ⟨b, hbB, hbx⟩ ↦ (le_antisymm hbx (hx1.2 (Or.inl ⟨b, hbB, le_rfl⟩) hbx)) ▸ hbB)
        (fun ⟨_, d, hdD, hdx⟩ ↦ False.elim (hdx.not_ge (hx2.2 (Or.inr hdD) hdx.le))),
      fun hxB ↦ ?_⟩
    have hle1 : ∀ y ∈ U₁_set, y ≤ x → x ≤ y := fun y hy hyx ↦ hy.elim
      (fun ⟨b, hbB, hby⟩ ↦ (A₁.eq hbB.1 hxB.1 (hby.trans hyx)) ▸ hby)
      (fun ⟨_, d, hdD, hdy⟩ ↦ False.elim ((hBD x hxB d hdD).2 (hdy.le.trans hyx)))
    exact ⟨⟨Or.inl ⟨x, hxB, le_rfl⟩, hle1⟩, ⟨Or.inl (Or.inl ⟨x, hxB, le_rfl⟩), fun y hy hyx ↦
      hy.elim (fun hy1 ↦ hle1 y hy1 hyx) (fun hyD ↦ False.elim ((hBD x hxB y hyD).2 hyx))⟩⟩
  have hss : U₁_set ⊂ U₁_set ∪ D := Set.subset_union_left.ssubset_of_ne fun heq ↦ by
    obtain ⟨d, hd⟩ := hD_conn.1; exact Set.disjoint_right.mp hU₁D hd (heq ▸ Or.inr hd)
  refine ⟨hss, Set.union_sdiff_cancel_left (Set.disjoint_iff_inter_eq_empty.mp hU₁D).subset,
    hD_conn, hmin_inter, fun hsub ↦ by simp [hlssIntervalClosure, hsub], fun hnt ↦ ?_⟩
  have hnot_sub : ¬ C.Subsingleton := fun hs ↦ hs.not_nontrivial hnt
  have hD_iff : ∀ z, z ∈ D ↔ ∃ x, Minimal (· ∈ C) x ∧ ∃ y, Maximal (· ∈ C) y ∧ x ≤ z ∧ z ≤ y :=
    fun z ↦ by simp only [D, hlssIntervalClosure, ite_eq_right hnot_sub, Set.mem_ofPred_eq]
  refine ⟨hnt.mono hC_sub_D, Set.ext fun x ↦ ?_, Set.ext fun y ↦ ?_⟩ <;>
    simp only [Set.mem_ofPred_eq]
  · exact ⟨fun hx ↦ let ⟨m, hm, _, _, hmx, _⟩ := (hD_iff x).mp hx.1
        (le_antisymm hmx (hx.2 (hC_sub_D hm.1) hmx)) ▸ hm,
      fun hx ↦ ⟨hC_sub_D hx.1, fun z hz hzx ↦ let ⟨m, hm, _, _, hmz, _⟩ := (hD_iff z).mp hz
        (hx.2 hm.1 (hmz.trans hzx)).trans hmz⟩⟩
  · exact ⟨fun hy ↦ let ⟨_, _, M, hM, _, hyM⟩ := (hD_iff y).mp hy.1
        (le_antisymm (hy.2 (hC_sub_D hM.1) hyM) hyM) ▸ hM,
      fun hy ↦ ⟨hC_sub_D hy.1, fun z hz hyz ↦ let ⟨_, _, M, hM, _, hzM⟩ := (hD_iff z).mp hz
        hzM.trans (hy.2 hM.1 (hyz.trans hzM))⟩⟩

private lemma minimal_of_mem_min_union_max {D : Set P} {x : P}
    (hdisj : Disjoint {z : P | Minimal (· ∈ D) z} {z : P | Maximal (· ∈ D) z})
    (hmin_ex : ∀ z ∈ D, ∃ m, m ≤ z ∧ Minimal (· ∈ D) m)
    (hmax_ex : ∀ z ∈ D, ∃ M, z ≤ M ∧ Maximal (· ∈ D) M) :
    (Minimal (· ∈ ({z : P | Minimal (· ∈ D) z} ∪ {z : P | Maximal (· ∈ D) z})) x ↔
      Minimal (· ∈ D) x) ∧
    (Maximal (· ∈ ({z : P | Minimal (· ∈ D) z} ∪ {z : P | Maximal (· ∈ D) z})) x ↔
      Maximal (· ∈ D) x) := by
  refine ⟨⟨fun hx ↦ hx.1.elim id fun hM ↦ False.elim ?_,
      fun hx ↦ ⟨Or.inl hx, fun _ hy hyx ↦ hx.2 (hy.elim (fun h ↦ h.1) (fun h ↦ h.1)) hyx⟩⟩,
    ⟨fun hx ↦ hx.1.elim (fun hm ↦ False.elim ?_) id,
      fun hx ↦ ⟨Or.inr hx, fun _ hy hxy ↦ hx.2 (hy.elim (fun h ↦ h.1) (fun h ↦ h.1)) hxy⟩⟩⟩
  · obtain ⟨m, hmx, hm⟩ := hmin_ex x hM.1
    exact Set.disjoint_left.mp hdisj hm ((le_antisymm hmx (hx.2 (Or.inl hm) hmx)) ▸ hM)
  · obtain ⟨M, hxM, hM⟩ := hmax_ex x hm.1
    exact Set.disjoint_left.mp hdisj hm ((le_antisymm (hx.2 (Or.inr hM) hxM) hxM) ▸ hM)

private lemma hlss_left_inv_aux [Finite P] {U₁ U₂ : UpperSet P}
    (hss : (U₁ : Set P) ⊂ (U₂ : Set P))
    (hconn : IsCompConnected ((U₂ : Set P) \ (U₁ : Set P)))
    {A₁ A₂ : Antichain P}
    (hA_conn : IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P)))
    (hA_eq : convexHull ℝ ({(hlssForwardPair U₁ U₂).1.charVec,
        (hlssForwardPair U₁ U₂).2.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({A₁.charVec, A₂.charVec} : Set (P → ℝ))) :
    convexHull ℝ ({(hlssBackwardPair A₁ A₂).1.charVec,
        (hlssBackwardPair A₁ A₂).2.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ)) := by
  classical
  have hpF := hlssForwardPair_spec hconn
  have hAB : (A₁ : Set P) ∩ (A₂ : Set P) =
        ((hlssForwardPair U₁ U₂).1 : Set P) ∩ ((hlssForwardPair U₁ U₂).2 : Set P) ∧
      symmDiff (A₁ : Set P) (A₂ : Set P) =
        symmDiff ((hlssForwardPair U₁ U₂).1 : Set P) ((hlssForwardPair U₁ U₂).2 : Set P) :=
    (antichain_pair_unique_of_convexHull_eq hpF.1
      (isEdge_chainPolytope_iff.mpr ⟨_, _, hpF.1, hpF.2.1, rfl⟩) hA_eq).elim
      (fun ⟨h1, h2⟩ ↦ by rw [h1, h2]; exact ⟨rfl, rfl⟩)
      (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Set.inter_comm, symmDiff_comm]; exact ⟨rfl, rfl⟩)
  have hpB := hlssBackwardPair_spec hA_conn
  have hD_eq : ((hlssBackwardPair A₁ A₂).2 : Set P) \ ((hlssBackwardPair A₁ A₂).1 : Set P) =
      (U₂ : Set P) \ (U₁ : Set P) := by
    rw [hpB.2.1]; dsimp only [hlssIntervalClosure]; set D := (U₂ : Set P) \ (U₁ : Set P)
    by_cases hsub : D.Subsingleton
    · have hsymmD : symmDiff (A₁ : Set P) (A₂ : Set P) = D := hAB.2.trans (hpF.2.2.2.1 hsub)
      rw [ite_eq_left (hsymmD.symm ▸ hsub), hsymmD]
    · have hnt : D.Nontrivial := Set.not_subsingleton_iff.mp hsub
      have hdisj := disjoint_min_max_of_isCompConnected_nontrivial hconn hnt
      have hsymm_mm : symmDiff (A₁ : Set P) (A₂ : Set P) =
          {x : P | Minimal (· ∈ D) x} ∪ {x : P | Maximal (· ∈ D) x} := hAB.2.trans (hpF.2.2.2.2 hnt)
      have hC_nt : (symmDiff (A₁ : Set P) (A₂ : Set P)).Nontrivial :=
        let ⟨d, hd⟩ := hconn.1
        let ⟨m, _, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ D) d hd
        let ⟨M, _, hM⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ D) d hd
        ⟨m, hsymm_mm.symm ▸ Or.inl hm, M, hsymm_mm.symm ▸ Or.inr hM,
          fun h ↦ Set.disjoint_left.mp hdisj hm (h ▸ hM)⟩
      rw [ite_eq_right (fun hs ↦ hs.not_nontrivial hC_nt),
        show {z : P | ∃ x, Minimal (· ∈ symmDiff (A₁ : Set P) (A₂ : Set P)) x ∧
            ∃ y, Maximal (· ∈ symmDiff (A₁ : Set P) (A₂ : Set P)) y ∧ x ≤ z ∧ z ≤ y} =
            {z : P | ∃ x, Minimal (· ∈ D) x ∧ ∃ y, Maximal (· ∈ D) y ∧ x ≤ z ∧ z ≤ y} by
          ext z; simp only [Set.mem_ofPred_eq, hsymm_mm,
            fun x ↦ (minimal_of_mem_min_union_max hdisj
              (exists_minimal_le_of_wellFoundedLT (· ∈ D))
              (exists_maximal_ge_of_wellFoundedGT (· ∈ D)) (x := x)).1,
            fun y ↦ (minimal_of_mem_min_union_max hdisj
              (exists_minimal_le_of_wellFoundedLT (· ∈ D))
              (exists_maximal_ge_of_wellFoundedGT (· ∈ D)) (x := y)).2],
        ← sdiff_upperSet_eq_intervalClosure]
  have hU₁_eq : (hlssBackwardPair A₁ A₂).1 = U₁ := SetLike.coe_injective <| by
    rw [upperSet_eq_reconstructed hpB.1, upperSet_eq_reconstructed hss,
      hpB.2.2.2.1, hAB.1, hpF.2.2.1, hD_eq]
  have hU₂_eq : (hlssBackwardPair A₁ A₂).2 = U₂ := SetLike.coe_injective <| by
    rw [← Set.union_sdiff_cancel hpB.1.subset, ← Set.union_sdiff_cancel hss.subset, hD_eq, hU₁_eq]
  rw [hU₁_eq, hU₂_eq]

private lemma hlss_right_inv_aux [Finite P] {A₁ A₂ : Antichain P}
    (hA_conn : IsCompConnected (symmDiff (A₁ : Set P) (A₂ : Set P)))
    {U₁ U₂ : UpperSet P} (hU_ss : (U₁ : Set P) ⊂ (U₂ : Set P))
    (hU_eq : convexHull ℝ ({(hlssBackwardPair A₁ A₂).1.charVec,
        (hlssBackwardPair A₁ A₂).2.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({U₁.charVec, U₂.charVec} : Set (P → ℝ))) :
    convexHull ℝ ({(hlssForwardPair U₁ U₂).1.charVec,
        (hlssForwardPair U₁ U₂).2.charVec} : Set (P → ℝ)) =
      convexHull ℝ ({A₁.charVec, A₂.charVec} : Set (P → ℝ)) := by
  have hpB := hlssBackwardPair_spec hA_conn
  obtain ⟨hU1_eq, hU2_eq⟩ := upperSet_pair_unique_of_convexHull_eq hpB.1 hU_ss
    (isEdge_orderPolytope_iff.mpr ⟨_, _, hpB.1, hpB.2.1 ▸ hpB.2.2.1, rfl⟩) hU_eq
  rw [← hU1_eq, ← hU2_eq]
  set C := symmDiff (A₁ : Set P) (A₂ : Set P)
  by_cases hsub : C.Subsingleton
  · have hD_eq : ((hlssBackwardPair A₁ A₂).2 : Set P) \ ((hlssBackwardPair A₁ A₂).1 : Set P) = C :=
      hpB.2.1.trans (hpB.2.2.2.2.1 hsub)
    obtain ⟨hpF1, hpF2⟩ := hlssForwardPair_coe_of_subsingleton (hD_eq.symm ▸ hsub)
    rw [hpB.2.2.2.1] at hpF1 hpF2; rw [hD_eq] at hpF2
    have hsing : ∀ {X Y : Antichain P}, symmDiff (X : Set P) (Y : Set P) = C →
        ∀ x, x ∈ (X : Set P) ∧ x ∉ (Y : Set P) →
        (Y : Set P) = (X : Set P) ∩ (Y : Set P) ∧
        (X : Set P) = ((X : Set P) ∩ (Y : Set P)) ∪ C := fun {X Y} hXY x ⟨hxX, hxY⟩ ↦ by
      have hxC : x ∈ C := hXY ▸ (Or.inl ⟨hxX, hxY⟩ : x ∈ symmDiff (X : Set P) (Y : Set P))
      refine ⟨Set.Subset.antisymm (fun y hyY ↦ ⟨by_contra fun hyX ↦ by
          have hyC : y ∈ C := hXY ▸ (Or.inr ⟨hyY, hyX⟩ : y ∈ symmDiff (X : Set P) (Y : Set P))
          exact hxY ((hsub hyC hxC) ▸ hyY), hyY⟩) Set.inter_subset_right,
        Set.ext fun y ↦ by
          classical
          simp only [Set.mem_union, Set.mem_inter_iff]
          exact ⟨fun hyX ↦ if hyY : y ∈ Y then Or.inl ⟨hyX, hyY⟩
              else Or.inr (hXY ▸ (Or.inl ⟨hyX, hyY⟩ : y ∈ symmDiff (X : Set P) (Y : Set P))),
            fun h ↦ h.elim And.left fun hyC ↦ (hsub hyC hxC) ▸ hxX⟩⟩
    obtain ⟨x, hx12 | hx21⟩ := hA_conn.1
    · obtain ⟨hY, hX⟩ := hsing rfl x hx12
      rw [SetLike.coe_injective (hpF1.trans hY.symm),
        SetLike.coe_injective (hpF2.trans hX.symm), Set.pair_comm]
    · obtain ⟨hY, hX⟩ := hsing (symmDiff_comm _ _) x hx21
      rw [Set.inter_comm] at hY hX
      rw [SetLike.coe_injective (hpF1.trans hY.symm), SetLike.coe_injective (hpF2.trans hX.symm)]
  · have hnt : C.Nontrivial := Set.not_subsingleton_iff.mp hsub
    have hspec := hpB.2.2.2.2.2 hnt
    obtain ⟨hpF1, hpF2⟩ := hlssForwardPair_coe_of_not_subsingleton
      (fun hs ↦ hs.not_nontrivial (hpB.2.1.symm ▸ hspec.1))
    rw [hpB.2.2.2.1, hpB.2.1, hspec.2.1] at hpF1; rw [hpB.2.2.2.1, hpB.2.1, hspec.2.2] at hpF2
    rcases antichain_pair_eq_min_max hA_conn hnt with ⟨hA1, hA2⟩ | ⟨hA1, hA2⟩
    · rw [SetLike.coe_injective (hpF1.trans hA1.symm), SetLike.coe_injective (hpF2.trans hA2.symm)]
    · rw [SetLike.coe_injective (hpF1.trans hA2.symm), SetLike.coe_injective (hpF2.trans hA1.symm),
        Set.pair_comm]

end HLSSHelpers

/-- **Hibi–Li–Sahara–Shikama edge bijection**: explicit equivalence between the edges of the order
polytope $\mathcal{O}(P)$ and the edges of the chain polytope $\mathcal{C}(P)$ for any finite
poset $P$. -/
public noncomputable def orderPolytopeEdgeEquivChainPolytopeEdge
    (P : Type*) [PartialOrder P] [Finite P] :
    {F : Set (P → ℝ) // Convex.IsEdge (orderPolytope P) F} ≃
      {F : Set (P → ℝ) // Convex.IsEdge (chainPolytope P) F} where
  toFun e :=
    let h := isEdge_orderPolytope_iff.mp e.2
    let p := hlssForwardPair h.choose h.choose_spec.choose
    ⟨convexHull ℝ ({p.1.charVec, p.2.charVec} : Set (P → ℝ)), isEdge_chainPolytope_iff.mpr
      ⟨p.1, p.2, (hlssForwardPair_spec h.choose_spec.choose_spec.2.1).1,
        (hlssForwardPair_spec h.choose_spec.choose_spec.2.1).2.1, rfl⟩⟩
  invFun e :=
    let h := isEdge_chainPolytope_iff.mp e.2
    let hc := h.choose_spec.choose_spec.2.1
    let p := hlssBackwardPair h.choose h.choose_spec.choose
    ⟨convexHull ℝ ({p.1.charVec, p.2.charVec} : Set (P → ℝ)), isEdge_orderPolytope_iff.mpr
      ⟨p.1, p.2, (hlssBackwardPair_spec hc).1,
        (hlssBackwardPair_spec hc).2.1 ▸ (hlssBackwardPair_spec hc).2.2.1, rfl⟩⟩
  left_inv e := Subtype.ext <| by
    dsimp only; let h := isEdge_orderPolytope_iff.mp e.2
    let h' := isEdge_chainPolytope_iff.mp (isEdge_chainPolytope_iff.mpr
      ⟨(hlssForwardPair h.choose h.choose_spec.choose).1,
       (hlssForwardPair h.choose h.choose_spec.choose).2,
       (hlssForwardPair_spec h.choose_spec.choose_spec.2.1).1,
       (hlssForwardPair_spec h.choose_spec.choose_spec.2.1).2.1, rfl⟩)
    exact (hlss_left_inv_aux h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1
      h'.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.2.2).trans
      h.choose_spec.choose_spec.2.2.symm
  right_inv e := Subtype.ext <| by
    dsimp only; let h := isEdge_chainPolytope_iff.mp e.2
    let h' := isEdge_orderPolytope_iff.mp (isEdge_orderPolytope_iff.mpr
      ⟨(hlssBackwardPair h.choose h.choose_spec.choose).1,
       (hlssBackwardPair h.choose h.choose_spec.choose).2,
       (hlssBackwardPair_spec h.choose_spec.choose_spec.2.1).1,
       (hlssBackwardPair_spec h.choose_spec.choose_spec.2.1).2.1 ▸
         (hlssBackwardPair_spec h.choose_spec.choose_spec.2.1).2.2.1, rfl⟩)
    exact (hlss_right_inv_aux h.choose_spec.choose_spec.2.1 h'.choose_spec.choose_spec.1
      h'.choose_spec.choose_spec.2.2).trans h.choose_spec.choose_spec.2.2.symm

/-- **Hibi–Li–Sahara–Shikama edge-count equality**: for every finite partially ordered set `P`,
the order polytope $\mathcal{O}(P)$ and the chain polytope $\mathcal{C}(P)$ have the same number
of edges ($f_1(\mathcal{O}(P)) = f_1(\mathcal{C}(P))$). -/
public theorem faceCount_orderPolytope_one_eq_chainPolytope
    (P : Type*) [PartialOrder P] [Finite P] :
    Convex.faceCount (orderPolytope P) 1 = Convex.faceCount (chainPolytope P) 1 := by
  rw [Convex.faceCount_def, Convex.faceCount_def]
  exact Nat.card_congr (orderPolytopeEdgeEquivChainPolytopeEdge P)

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma not_isCompConnected_univ_discreteTwo :
    ¬ IsCompConnected (Set.univ : Set Antichain.DiscreteTwo) := fun h ↦
  (isCompConnected_iff_not_exists_partition.mp h).2
    ⟨{.t0}, {.t1}, Set.singleton_nonempty _, Set.singleton_nonempty _,
      Set.disjoint_singleton.mpr (by decide), by ext x; cases x <;> simp, fun _ ha _ hb ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb
        simp only [Antichain.DiscreteTwo.le_iff]; exact ⟨by decide, by decide⟩⟩

/-- Positive edge witness on the nontrivial chain `Fin 2`: the segment between the empty upper set
`⊤` and `{1}` is an edge of `Order.orderPolytope (Fin 2)`. -/
public theorem isEdge_orderPolytope_fin_two :
    Convex.IsEdge (orderPolytope (Fin 2))
      (convexHull ℝ ({(⊤ : UpperSet (Fin 2)).charVec, (UpperSet.Ici (1 : Fin 2)).charVec} :
        Set (Fin 2 → ℝ))) := by
  refine isEdge_orderPolytope_iff.mpr ⟨⊤, UpperSet.Ici 1,
    Set.empty_ssubset.mpr ⟨1, Set.mem_Ici.mpr le_rfl⟩, ?_, rfl⟩
  rw [show (UpperSet.Ici (1 : Fin 2) : Set (Fin 2)) \ ((⊤ : UpperSet (Fin 2)) : Set (Fin 2)) =
      {1} by
    ext x; simp only [Set.mem_sdiff, UpperSet.coe_top, Set.mem_empty_iff_false, not_false_eq_true,
      and_true, UpperSet.coe_Ici, Set.mem_Ici, Set.mem_singleton_iff]; fin_cases x <;> decide]
  exact isCompConnected_singleton (1 : Fin 2)

/-- Negative edge witness on `Order.Antichain.DiscreteTwo`: the diagonal segment between `⊤` (empty
upper set) and `⊥` (full upper set) is not an edge of `Order.orderPolytope Antichain.DiscreteTwo`,
since their difference `{t0, t1}` is disconnected. -/
public theorem not_isEdge_orderPolytope_discreteTwo_diag :
    ¬ Convex.IsEdge (orderPolytope Antichain.DiscreteTwo)
      (convexHull ℝ ({(⊤ : UpperSet Antichain.DiscreteTwo).charVec,
        (⊥ : UpperSet Antichain.DiscreteTwo).charVec} : Set (Antichain.DiscreteTwo → ℝ))) := by
  intro hF; obtain ⟨U₁, U₂, hss, hconn, heq⟩ := isEdge_orderPolytope_iff.mp hF
  obtain ⟨rfl, rfl⟩ := upperSet_pair_unique_of_convexHull_eq
    (Set.empty_ssubset.mpr ⟨Antichain.DiscreteTwo.t0, Set.mem_univ _⟩) hss hF heq
  exact not_isCompConnected_univ_discreteTwo (by simpa using hconn)

/-- Positive edge witness on the nontrivial chain `Fin 2`: the segment between `⊥` and
`Antichain.singleton 0` is an edge of `Order.chainPolytope (Fin 2)`. -/
public theorem isEdge_chainPolytope_fin_two :
    Convex.IsEdge (chainPolytope (Fin 2))
      (convexHull ℝ ({(⊥ : Antichain (Fin 2)).charVec, (Antichain.singleton (0 : Fin 2)).charVec} :
        Set (Fin 2 → ℝ))) := by
  refine isEdge_chainPolytope_iff.mpr ⟨⊥, Antichain.singleton 0,
    (Antichain.singleton_ne_bot 0).symm, ?_, rfl⟩
  rw [show symmDiff ((⊥ : Antichain (Fin 2)) : Set (Fin 2))
      ((Antichain.singleton (0 : Fin 2)) : Set (Fin 2)) = {0} by simp]
  exact isCompConnected_singleton (0 : Fin 2)

/-- Negative edge witness on `Order.Antichain.DiscreteTwo`: the diagonal segment between `⊥` and
the full antichain `{t0, t1}` is not an edge of `Order.chainPolytope Antichain.DiscreteTwo`. -/
public theorem not_isEdge_chainPolytope_discreteTwo_diag :
    ¬ Convex.IsEdge (chainPolytope Antichain.DiscreteTwo)
      (convexHull ℝ ({(⊥ : Antichain Antichain.DiscreteTwo).charVec,
        (⟨Set.univ, fun _ _ _ _ hne hle ↦ hne hle⟩ : Antichain Antichain.DiscreteTwo).charVec} :
        Set (Antichain.DiscreteTwo → ℝ))) := by
  set full : Antichain Antichain.DiscreteTwo := ⟨Set.univ, fun _ _ _ _ hne hle ↦ hne hle⟩
  intro hF; obtain ⟨A₁, A₂, _, hconn, heq⟩ := isEdge_chainPolytope_iff.mp hF
  have hne : (⊥ : Antichain Antichain.DiscreteTwo) ≠ full := fun h ↦
    (h ▸ Set.mem_univ _ : Antichain.DiscreteTwo.t0 ∈ (⊥ : Antichain Antichain.DiscreteTwo))
  have hsymm : symmDiff (A₁ : Set Antichain.DiscreteTwo) (A₂ : Set Antichain.DiscreteTwo) =
      Set.univ := by
    rcases antichain_pair_unique_of_convexHull_eq hne hF heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · rw [Antichain.coe_bot, show (full : Set Antichain.DiscreteTwo) = Set.univ from rfl]
      exact Set.ext fun _ ↦ by simp [Set.mem_symmDiff]
  exact not_isCompConnected_univ_discreteTwo (hsymm ▸ hconn)

end Witnesses

end Order
