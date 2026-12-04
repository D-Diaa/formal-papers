/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.Straszewicz
public import PaperLib.Optimization.LatticeFree.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Extreme

/-!
# L-Reduction, L-Closure, Face Hereditariness, and Polyhedral Face Exposure

Foundational cutting-plane closure infrastructure in
`namespace PaperLib.Optimization.CuttingPlanes`:

1. **L-reduction and L-closure**: given a forbidden set `L` and a set `K`, the `L`-reduction
   `lReduction L K = convexHull ℝ (K \ interior L)` convexifies the points outside `interior L`.
   For a family `𝓛 : Set (Set E)`, the `𝓛`-closure `lClosure 𝓛 K = K ∩ ⋂ L ∈ 𝓛, lReduction L K`
   intersects `K` with all `L`-reductions, preserving convexity and all mixed-integer points when
   every `L ∈ 𝓛` is lattice-free on `mixedIntPoints I`.
2. **Face decomposition and hereditary property**: positive convex combinations lying in a convex
   face `F` of a convex set `K` decompose exclusively into points of `F`
   (`mem_of_sum_smul_mem_convexFace`, `mem_of_fin_sum_smul_mem_convexFace`), and both
   `lReduction` and `lClosure` commute unconditionally with convex faces (`lReduction_convexFace`,
   `lClosure_convexFace`) with no convexity or full-dimensionality assumptions on `L ∈ 𝓛`.
3. **Closed convex set halfspace characterization**: using `negSupportingHalfspace` and Hahn–Banach
   separation, for every closed convex set `T` (either `T.Nonempty`, or `[Nontrivial E]` without
   nonemptiness) and every convex set `C`, the `𝓛`-closure over halfspaces with `T`-disjoint
   interior recovers `C ∩ T` (`lClosure_halfspaceDisjointFamily_eq_of_nonempty`,
   `lClosure_halfspaceDisjointFamily_eq_of_nontrivial`).
4. **Polyhedral halfspace face-exposing theorem**: every nonempty convex face of a matrix halfspace
   polyhedron `A.halfspacePolyhedron b` is cut out by a finite active-constraint subset
   (`exists_active_finset_eq_of_isConvexFace_halfspacePolyhedron`) and exposed by a valid linear
   inequality (`exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron`, and its rational
   counterpart `exists_rat_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron`).
5. **Non-vacuity and sharpness witnesses on `Fin 2 → ℝ`**: concrete hereditary `lClosure` witness on
   a non-exposed convex face, and sharpness counterexample showing extremality cannot be omitted in
   `lClosure_convexFace`.

## Main declarations

- `lReduction`, `lReduction_def`, `convex_lReduction`, `sdiff_interior_subset_lReduction`,
  `lReduction_subset_of_convex`, `lReduction_mono_right`, `lReduction_anti_left`,
  `lReduction_eq_self_of_disjoint`, `lReduction_eq_sdiff_of_convex`
- `lClosure`, `mem_lClosure_iff`, `lClosure_subset`, `convex_lClosure`,
  `lClosure_eq_iInter_of_nonempty`, `lClosure_empty`, `lClosure_singleton`,
  `lClosure_singleton_of_convex`, `lClosure_union`, `lClosure_anti`, `lClosure_mono`
- `lReduction_inter_mixedIntPoints_eq`, `lClosure_inter_mixedIntPoints_eq`
- `mem_of_sum_smul_mem_convexFace`, `mem_of_fin_sum_smul_mem_convexFace`,
  `lReduction_convexFace`, `lClosure_convexFace`
- `negSupportingHalfspace`, `mem_negSupportingHalfspace_iff`,
  `convex_negSupportingHalfspace`, `isClosed_negSupportingHalfspace`,
  `interior_negSupportingHalfspace`, `sdiff_interior_negSupportingHalfspace`,
  `lReduction_negSupportingHalfspace`, `halfspaceDisjointFamily`,
  `mem_halfspaceDisjointFamily_iff`, `lClosure_halfspaceDisjointFamily_eq_of_nonempty`,
  `lClosure_halfspaceDisjointFamily_eq_of_nontrivial`
- `exists_active_finset_eq_of_isConvexFace_halfspacePolyhedron`,
  `exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron`,
  `exists_rat_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron`
- `exists_convex_not_isExtreme_lClosure_ne_fin_two`
-/

public section

open Set

namespace PaperLib.Optimization.CuttingPlanes

/-! ### 1. L-Reduction and L-Closure -/

section LReductionAndClosure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The `L`-reduction of `K`: the convex hull of points in `K` outside `interior L`. -/
def lReduction (L K : Set E) : Set E :=
  convexHull ℝ (K \ interior L)

/-- Definitional equality for `lReduction`. -/
theorem lReduction_def (L K : Set E) :
    lReduction L K = convexHull ℝ (K \ interior L) := by
  rfl

/-- Every `L`-reduction is convex. -/
theorem convex_lReduction (L K : Set E) : Convex ℝ (lReduction L K) :=
  convex_convexHull ℝ (K \ interior L)

/-- Points of `K` outside `interior L` lie in `lReduction L K`. -/
theorem sdiff_interior_subset_lReduction (L K : Set E) :
    K \ interior L ⊆ lReduction L K :=
  subset_convexHull ℝ (K \ interior L)

/-- For a convex set `K`, its `L`-reduction is contained in `K`. -/
theorem lReduction_subset_of_convex (L : Set E) {K : Set E} (hK : Convex ℝ K) :
    lReduction L K ⊆ K :=
  convexHull_min sdiff_subset hK

/-- `lReduction` is monotone in its set argument `K`. -/
theorem lReduction_mono_right (L : Set E) {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) :
    lReduction L K₁ ⊆ lReduction L K₂ :=
  convexHull_mono (sdiff_subset_sdiff_left h)

/-- `lReduction` is antitone in its forbidden-set argument `L`. -/
theorem lReduction_anti_left {L₁ L₂ : Set E} (K : Set E) (h : L₁ ⊆ L₂) :
    lReduction L₂ K ⊆ lReduction L₁ K :=
  convexHull_mono (sdiff_subset_sdiff_right (interior_mono h))

/-- If `interior L` is disjoint from a convex set `K`, then `lReduction L K = K`. -/
theorem lReduction_eq_self_of_disjoint {L K : Set E} (hK : Convex ℝ K)
    (hdisj : Disjoint (interior L) K) :
    lReduction L K = K := by
  rw [lReduction_def, sdiff_eq_left.mpr hdisj.symm, hK.convexHull_eq]

/-- If `K \ interior L` is already convex, then `lReduction L K = K \ interior L`. -/
theorem lReduction_eq_sdiff_of_convex {L K : Set E} (h : Convex ℝ (K \ interior L)) :
    lReduction L K = K \ interior L :=
  h.convexHull_eq

/-- The `𝓛`-closure of `K`: the intersection of `K` with `lReduction L K` for all `L ∈ 𝓛`. -/
def lClosure (𝓛 : Set (Set E)) (K : Set E) : Set E :=
  K ∩ ⋂ L ∈ 𝓛, lReduction L K


/-- Membership characterization for `lClosure`. -/
@[grind =]
theorem mem_lClosure_iff {𝓛 : Set (Set E)} {K : Set E} {x : E} :
    x ∈ lClosure 𝓛 K ↔ x ∈ K ∧ ∀ L ∈ 𝓛, x ∈ lReduction L K := by
  simp only [lClosure, mem_inter_iff, mem_iInter₂]

/-- The `𝓛`-closure of `K` is always a subset of `K`. -/
theorem lClosure_subset (𝓛 : Set (Set E)) (K : Set E) :
    lClosure 𝓛 K ⊆ K :=
  inter_subset_left

/-- The `𝓛`-closure of a convex set is convex. -/
theorem convex_lClosure (𝓛 : Set (Set E)) {K : Set E} (hK : Convex ℝ K) :
    Convex ℝ (lClosure 𝓛 K) :=
  hK.inter (convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_lReduction _ _)

/-- For a convex set `K` and nonempty family `𝓛`, `lClosure 𝓛 K` reduces to the indexed
intersection `⋂ L ∈ 𝓛, lReduction L K`. -/
theorem lClosure_eq_iInter_of_nonempty {𝓛 : Set (Set E)} {K : Set E}
    (hK : Convex ℝ K) (h𝓛 : 𝓛.Nonempty) :
    lClosure 𝓛 K = ⋂ L ∈ 𝓛, lReduction L K := by
  obtain ⟨L₀, hL₀⟩ := h𝓛
  exact inter_eq_right.mpr ((iInter₂_subset L₀ hL₀).trans (lReduction_subset_of_convex L₀ hK))

/-- The closure with respect to the empty family leaves `K` unchanged. -/
@[simp]
theorem lClosure_empty (K : Set E) :
    lClosure (∅ : Set (Set E)) K = K := by
  ext x
  simp [mem_lClosure_iff]

/-- The closure with respect to a singleton family `{L}` equals `K ∩ lReduction L K`. -/
theorem lClosure_singleton (L K : Set E) :
    lClosure ({L} : Set (Set E)) K = K ∩ lReduction L K := by
  ext x
  simp [mem_lClosure_iff]

/-- For a convex set `K`, the closure with respect to `{L}` equals `lReduction L K`. -/
theorem lClosure_singleton_of_convex (L : Set E) {K : Set E} (hK : Convex ℝ K) :
    lClosure ({L} : Set (Set E)) K = lReduction L K := by
  rw [lClosure_singleton, inter_eq_right.mpr (lReduction_subset_of_convex L hK)]

/-- The closure with respect to `𝓛₁ ∪ 𝓛₂` equals the intersection of the two closures. -/
theorem lClosure_union (𝓛₁ 𝓛₂ : Set (Set E)) (K : Set E) :
    lClosure (𝓛₁ ∪ 𝓛₂) K = lClosure 𝓛₁ K ∩ lClosure 𝓛₂ K := by
  ext x
  simp only [mem_lClosure_iff, mem_inter_iff, mem_union]
  exact ⟨fun ⟨hxK, h⟩ ↦ ⟨⟨hxK, fun L hL ↦ h L (Or.inl hL)⟩, ⟨hxK, fun L hL ↦ h L (Or.inr hL)⟩⟩,
    fun ⟨⟨hxK, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hxK, fun L hL ↦ hL.elim (h₁ L) (h₂ L)⟩⟩

/-- `lClosure` is antitone in the family `𝓛`. -/
theorem lClosure_anti {𝓛₁ 𝓛₂ : Set (Set E)} (K : Set E) (h : 𝓛₁ ⊆ 𝓛₂) :
    lClosure 𝓛₂ K ⊆ lClosure 𝓛₁ K := by
  intro x hx
  rw [mem_lClosure_iff] at hx ⊢
  exact ⟨hx.1, fun L hL ↦ hx.2 L (h hL)⟩

/-- `lClosure` is monotone in the set `K`. -/
theorem lClosure_mono (𝓛 : Set (Set E)) {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) :
    lClosure 𝓛 K₁ ⊆ lClosure 𝓛 K₂ := by
  intro x hx
  rw [mem_lClosure_iff] at hx ⊢
  exact ⟨h hx.1, fun L hL ↦ lReduction_mono_right L h (hx.2 L hL)⟩

end LReductionAndClosure

section MixedIntegerValidity

open Optimization.LatticeFree

variable {ι : Type*}

/-- If `K` is convex and `L` is lattice-free on `mixedIntPoints I`, then `lReduction L K` has
the exact same mixed-integer points as `K`. -/
theorem lReduction_inter_mixedIntPoints_eq {I : Set ι} {L K : Set (ι → ℝ)}
    (hK : Convex ℝ K) (hL : IsLatticeFreeOn (mixedIntPoints I) L) :
    lReduction L K ∩ mixedIntPoints I = K ∩ mixedIntPoints I := by
  refine Subset.antisymm (inter_subset_inter_left _ (lReduction_subset_of_convex L hK)) ?_
  rintro x ⟨hxK, hxI⟩
  refine ⟨sdiff_interior_subset_lReduction L K ⟨hxK, ?_⟩, hxI⟩
  exact disjoint_right.mp (isLatticeFreeOn_iff.mp hL) hxI

/-- If `K` is convex and every `L ∈ 𝓛` is lattice-free on `mixedIntPoints I`, then `lClosure 𝓛 K`
has the exact same mixed-integer points as `K`. -/
theorem lClosure_inter_mixedIntPoints_eq {I : Set ι} {𝓛 : Set (Set (ι → ℝ))} {K : Set (ι → ℝ)}
    (hK : Convex ℝ K) (h𝓛 : ∀ L ∈ 𝓛, IsLatticeFreeOn (mixedIntPoints I) L) :
    lClosure 𝓛 K ∩ mixedIntPoints I = K ∩ mixedIntPoints I := by
  refine Subset.antisymm (inter_subset_inter_left _ (lClosure_subset 𝓛 K)) ?_
  rintro x ⟨hxK, hxI⟩
  refine ⟨mem_lClosure_iff.mpr ⟨hxK, fun L hL ↦ ?_⟩, hxI⟩
  have hmem : x ∈ lReduction L K ∩ mixedIntPoints I :=
    (lReduction_inter_mixedIntPoints_eq hK (h𝓛 L hL)).symm ▸ ⟨hxK, hxI⟩
  exact hmem.1

end MixedIntegerValidity

/-! ### 2. Face Decomposition and Hereditary Property -/

section FaceHereditary

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Any point of a convex face `F` of a convex set `K` written as a strictly positive convex
combination of points of `K` has all summands in `F`. -/
theorem mem_of_sum_smul_mem_convexFace {ι : Type*} {K F : Set E}
    (hK : Convex ℝ K) (hF : Set.IsConvexFace K F) {t : Finset ι} (ht : t.Nonempty)
    {w : ι → ℝ} {p : ι → E} (hw_pos : ∀ i ∈ t, 0 < w i) (hw_sum : ∑ i ∈ t, w i = 1)
    (hp : ∀ i ∈ t, p i ∈ K) (hz : (∑ i ∈ t, w i • p i) ∈ F) :
    ∀ i ∈ t, p i ∈ F := by
  have _hne : t.Nonempty := ht
  have hcm : t.centerMass w p ∈ F := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
  have hconv : convexHull ℝ (p '' t) ⊆ K :=
    convexHull_min (Set.image_subset_iff.mpr hp) hK
  exact fun i hi ↦ hF.isExtreme.mem_of_centerMass_mem hw_pos hconv hcm hi

/-- `Fin r` specialization (`r ≥ 1`) of `mem_of_sum_smul_mem_convexFace`. -/
theorem mem_of_fin_sum_smul_mem_convexFace {r : ℕ} (hr : 0 < r) {K F : Set E}
    (hK : Convex ℝ K) (hF : Set.IsConvexFace K F) {w : Fin r → ℝ} {p : Fin r → E}
    (hw_pos : ∀ i : Fin r, 0 < w i) (hw_sum : ∑ i : Fin r, w i = 1)
    (hp : ∀ i : Fin r, p i ∈ K) (hz : (∑ i : Fin r, w i • p i) ∈ F) :
    ∀ i : Fin r, p i ∈ F := by
  have ht : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  exact fun i ↦ mem_of_sum_smul_mem_convexFace hK hF ht (fun j _ ↦ hw_pos j)
    hw_sum (fun j _ ↦ hp j) hz i (Finset.mem_univ i)

end Algebra

section Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- `lReduction` commutes with every convex face `F` of a convex set `K`, without convexity or
full-dimensionality assumptions on `L`. -/
theorem lReduction_convexFace (L : Set E) {K F : Set E}
    (hK : Convex ℝ K) (hF : Set.IsConvexFace K F) :
    lReduction L F = lReduction L K ∩ F := by
  refine Subset.antisymm
    (subset_inter (lReduction_mono_right L hF.subset) (lReduction_subset_of_convex L hF.convex)) ?_
  have hsub : convexHull ℝ (K \ interior L) ⊆ K := lReduction_subset_of_convex L hK
  have hext := hF.isExtreme.convexHull_inter_subset hsub
  have hinter : (K \ interior L) ∩ F ⊆ F \ interior L := fun _ ⟨⟨_, hxL⟩, hxF⟩ ↦ ⟨hxF, hxL⟩
  exact hext.trans (convexHull_mono hinter)

/-- `lClosure` commutes with every convex face `F` of a convex set `K`, with no extra assumptions
on the sets `L ∈ 𝓛`. -/
theorem lClosure_convexFace (𝓛 : Set (Set E)) {K F : Set E}
    (hK : Convex ℝ K) (hF : Set.IsConvexFace K F) :
    lClosure 𝓛 F = lClosure 𝓛 K ∩ F := by
  ext x
  simp only [mem_lClosure_iff, mem_inter_iff]
  constructor
  · rintro ⟨hxF, hL⟩
    refine ⟨⟨hF.subset hxF, fun L hLmem ↦ ?_⟩, hxF⟩
    have hx := hL L hLmem
    rw [lReduction_convexFace L hK hF] at hx
    exact hx.1
  · rintro ⟨⟨_, hL⟩, hxF⟩
    refine ⟨hxF, fun L hLmem ↦ ?_⟩
    rw [lReduction_convexFace L hK hF]
    exact ⟨hL L hLmem, hxF⟩

end Topology

end FaceHereditary

/-! ### 3. Closed Convex Set Halfspace Intersection-Cut Characterization -/

section HalfspaceCharacterization

section BasicHalfspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Open-complement closed halfspace `{z | β ≤ f z}` associated with a continuous linear
functional `f : StrongDual ℝ E` and threshold `β : ℝ`. -/
def negSupportingHalfspace (f : StrongDual ℝ E) (β : ℝ) : Set E :=
  {z | β ≤ f z}


/-- Membership characterization for `negSupportingHalfspace`. -/
@[simp, grind =]
theorem mem_negSupportingHalfspace_iff {f : StrongDual ℝ E} {β : ℝ} {z : E} :
    z ∈ negSupportingHalfspace f β ↔ β ≤ f z := by
  exact Iff.rfl

private lemma negSupportingHalfspace_eq_supportingHalfspace (f : StrongDual ℝ E) (β : ℝ) :
    negSupportingHalfspace f β = (-f).supportingHalfspace (-β) := by
  ext z
  simp only [mem_negSupportingHalfspace_iff, ContinuousLinearMap.mem_supportingHalfspace_iff,
    neg_apply, neg_le_neg_iff]

/-- Every `negSupportingHalfspace` is convex. -/
theorem convex_negSupportingHalfspace (f : StrongDual ℝ E) (β : ℝ) :
    Convex ℝ (negSupportingHalfspace f β) := by
  rw [negSupportingHalfspace_eq_supportingHalfspace]
  exact (-f).convex_supportingHalfspace (-β)

/-- Every `negSupportingHalfspace` is closed. -/
theorem isClosed_negSupportingHalfspace (f : StrongDual ℝ E) (β : ℝ) :
    IsClosed (negSupportingHalfspace f β) := by
  rw [negSupportingHalfspace_eq_supportingHalfspace]
  exact (-f).isClosed_supportingHalfspace (-β)

/-- Family of `negSupportingHalfspace` sets with nonzero functional whose interior is disjoint from
`T`. -/
def halfspaceDisjointFamily (T : Set E) : Set (Set E) :=
  {L | (∃ (f : StrongDual ℝ E) (β : ℝ), f ≠ 0 ∧ L = negSupportingHalfspace f β) ∧
    Disjoint (interior L) T}


/-- Membership characterization for `halfspaceDisjointFamily`. -/
@[grind =]
theorem mem_halfspaceDisjointFamily_iff {T L : Set E} :
    L ∈ halfspaceDisjointFamily T ↔
      (∃ (f : StrongDual ℝ E) (β : ℝ), f ≠ 0 ∧ L = negSupportingHalfspace f β) ∧
        Disjoint (interior L) T := by
  exact Iff.rfl

end BasicHalfspace

section TopologicalHalfspace

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E]

/-- For nonzero `f`, the interior of `negSupportingHalfspace f β` is `{z | β < f z}`. -/
theorem interior_negSupportingHalfspace {f : StrongDual ℝ E} (hf : f ≠ 0) (β : ℝ) :
    interior (negSupportingHalfspace f β) = {z | β < f z} := by
  rw [negSupportingHalfspace_eq_supportingHalfspace,
    ContinuousLinearMap.interior_supportingHalfspace (neg_ne_zero.mpr hf) (-β)]
  ext z
  simp only [mem_ofPred_eq, neg_apply, neg_lt_neg_iff]

/-- Removing the interior of `negSupportingHalfspace f β` from `C` intersects `C` with
`f.supportingHalfspace β` when `f ≠ 0`. -/
theorem sdiff_interior_negSupportingHalfspace {f : StrongDual ℝ E} (hf : f ≠ 0) (β : ℝ)
    (C : Set E) :
    C \ interior (negSupportingHalfspace f β) = C ∩ f.supportingHalfspace β := by
  rw [interior_negSupportingHalfspace hf β]
  ext z
  simp only [mem_sdiff, mem_ofPred_eq, not_lt, mem_inter_iff,
    ContinuousLinearMap.mem_supportingHalfspace_iff]

/-- When `C` is convex and `f ≠ 0`, `lReduction (negSupportingHalfspace f β) C` equals
`C ∩ f.supportingHalfspace β`. -/
theorem lReduction_negSupportingHalfspace {f : StrongDual ℝ E} (hf : f ≠ 0) (β : ℝ)
    {C : Set E} (hC : Convex ℝ C) :
    lReduction (negSupportingHalfspace f β) C = C ∩ f.supportingHalfspace β := by
  rw [lReduction_def, sdiff_interior_negSupportingHalfspace hf β C,
    (hC.inter (f.convex_supportingHalfspace β)).convexHull_eq]

end TopologicalHalfspace

section HahnBanachClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a nonempty closed convex set `T` and any convex set `C`, taking the `L`-closure over all
nonzero halfspaces with `T`-disjoint interior yields `C ∩ T`. -/
theorem lClosure_halfspaceDisjointFamily_eq_of_nonempty {T C : Set E}
    (hTconv : Convex ℝ T) (hTclosed : IsClosed T) (hTne : T.Nonempty) (hC : Convex ℝ C) :
    lClosure (halfspaceDisjointFamily T) C = C ∩ T := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxC, hxT⟩ ↦ ?_)
  · rw [mem_lClosure_iff] at hx
    refine ⟨hx.1, ?_⟩
    by_contra hxT
    obtain ⟨f, u, hfx, hfT⟩ := geometric_hahn_banach_point_closed hTconv hTclosed hxT
    let g : StrongDual ℝ E := -f
    let β : ℝ := -u
    have hgx : β < g x := by simp only [g, β, neg_apply, neg_lt_neg_iff]; exact hfx
    have hgT : ∀ b ∈ T, g b < β := fun b hb ↦ by
      simp only [g, β, neg_apply, neg_lt_neg_iff]
      exact hfT b hb
    have hgne : g ≠ 0 := by
      obtain ⟨y₀, hy₀⟩ := hTne
      intro hg0
      have h0 : g y₀ < g x := (hgT y₀ hy₀).trans hgx
      simp [hg0] at h0
    let L : Set E := negSupportingHalfspace g β
    have hLdisj : Disjoint (interior L) T := by
      rw [interior_negSupportingHalfspace hgne β, disjoint_left]
      intro b hbL hbT
      exact (hgT b hbT).not_ge (le_of_lt hbL)
    have hLmem : L ∈ halfspaceDisjointFamily T := ⟨⟨g, β, hgne, rfl⟩, hLdisj⟩
    have hxL := hx.2 L hLmem
    rw [lReduction_negSupportingHalfspace hgne β hC] at hxL
    exact hgx.not_ge hxL.2
  · rw [mem_lClosure_iff]
    refine ⟨hxC, fun L hL ↦ sdiff_interior_subset_lReduction L C ⟨hxC, ?_⟩⟩
    exact disjoint_right.mp hL.2 hxT

/-- In a nontrivial normed space, for every closed convex set `T` (possibly empty) and convex set
`C`, taking the `L`-closure over all nonzero halfspaces with `T`-disjoint interior yields
`C ∩ T`. -/
theorem lClosure_halfspaceDisjointFamily_eq_of_nontrivial [Nontrivial E] {T C : Set E}
    (hTconv : Convex ℝ T) (hTclosed : IsClosed T) (hC : Convex ℝ C) :
    lClosure (halfspaceDisjointFamily T) C = C ∩ T := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · rw [inter_empty, eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_lClosure_iff] at hx
    obtain ⟨y, hyx⟩ := exists_ne x
    obtain ⟨f, hfyx⟩ := geometric_hahn_banach_point_point hyx.symm
    have hfne : f ≠ 0 := by
      intro hf0
      simp [hf0] at hfyx
    let β : ℝ := f x - 1
    let L : Set E := negSupportingHalfspace f β
    have hLmem : L ∈ halfspaceDisjointFamily (∅ : Set E) :=
      ⟨⟨f, β, hfne, rfl⟩, disjoint_empty _⟩
    have hxL := hx.2 L hLmem
    rw [lReduction_negSupportingHalfspace hfne β hC] at hxL
    have hle : f x ≤ f x - 1 := hxL.2
    linarith
  · exact lClosure_halfspaceDisjointFamily_eq_of_nonempty hTconv hTclosed hTne hC

end HahnBanachClosure

end HalfspaceCharacterization

/-! ### 4. Polyhedral Halfspace Face-Exposing Theorem -/

section PolyhedralFaceExposure

private lemma exists_strict_inactive_point_halfspace {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (b : m → ℝ) {F : Set (ι → ℝ)}
    (hFconv : Convex ℝ F) (hFne : F.Nonempty) (hle : ∀ x ∈ F, ∀ i, A i ⬝ᵥ x ≤ b i)
    (B : Finset m) (hB_lt : ∀ i ∈ B, ∃ x ∈ F, A i ⬝ᵥ x < b i) :
    ∃ q₀ ∈ F, ∀ i ∈ B, A i ⬝ᵥ q₀ < b i := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · obtain ⟨q₀, hq₀⟩ := hFne
    exact ⟨q₀, hq₀, fun _ hi ↦ False.elim (Finset.notMem_empty _ hi)⟩
  · choose pts hptsF hpts_lt using hB_lt
    let p : m → ι → ℝ := fun i ↦ if hi : i ∈ B then pts i hi else 0
    have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
    refine ⟨∑ i ∈ B, (B.card : ℝ)⁻¹ • p i, hFconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
      (fun i hi ↦ by simpa [p, hi] using hptsF i hi), fun j hj ↦ ?_⟩
    rw [show A j ⬝ᵥ (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i) =
        (B.card : ℝ)⁻¹ * ∑ i ∈ B, A j ⬝ᵥ p i by
      simp [dotProduct_sum, dotProduct_smul, smul_eq_mul, Finset.mul_sum], inv_mul_lt_iff₀ hcard]
    simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_lt_sum (f := fun i ↦ A j ⬝ᵥ p i)
      (g := fun _ ↦ b j) (fun i hi ↦ by simpa [p, hi] using hle _ (hptsF i hi) j)
      ⟨j, hj, by simpa [p, hj] using hpts_lt j hj⟩

/-- Every nonempty convex face `F` of a finite-row matrix halfspace polyhedron
`A.halfspacePolyhedron b` is cut out by a finite active-constraint finset `Iact : Finset m`. -/
theorem exists_active_finset_eq_of_isConvexFace_halfspacePolyhedron
    {m ι : Type*} [Finite m] [Fintype ι]
    (A : Matrix m ι ℝ) (b : m → ℝ) {F : Set (ι → ℝ)}
    (hF : Set.IsConvexFace (A.halfspacePolyhedron b) F) (hFne : F.Nonempty) :
    ∃ Iact : Finset m,
      F = A.halfspacePolyhedron b ∩ {x | ∀ i ∈ Iact, A i ⬝ᵥ x = b i} := by
  classical
  let hfm : Fintype m := Fintype.ofFinite m
  let P : Set (ι → ℝ) := A.halfspacePolyhedron b
  have hle_P : ∀ x ∈ P, ∀ i : m, A i ⬝ᵥ x ≤ b i := fun x hx i ↦
    (Matrix.mem_halfspacePolyhedron_iff.mp hx) i
  let Iact : Finset m := Finset.univ.filter (fun i ↦ ∀ x ∈ F, A i ⬝ᵥ x = b i)
  let Iinact : Finset m := Finset.univ.filter (fun i ↦ i ∉ Iact)
  obtain ⟨q₀, hq₀F, hq₀_lt⟩ := exists_strict_inactive_point_halfspace A b hF.convex hFne
    (fun x hx ↦ hle_P x (hF.subset hx)) Iinact fun i hi ↦ by
      have hnot : ¬ ∀ x ∈ F, A i ⬝ᵥ x = b i := fun h ↦
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      push Not at hnot
      obtain ⟨x, hxF, hne⟩ := hnot
      exact ⟨x, hxF, lt_of_le_of_ne (hle_P x (hF.subset hxF) i) hne⟩
  refine ⟨Iact, Subset.antisymm (fun x hxF ↦ ⟨hF.subset hxF, fun i hi ↦
    (Finset.mem_filter.mp hi).2 x hxF⟩) ?_⟩
  rintro p ⟨hpP, hp_act⟩
  let M : ℝ := 1 + ∑ i ∈ Iinact, |A i ⬝ᵥ (q₀ - p)| / (b i - A i ⬝ᵥ q₀)
  have hterm_nn : ∀ i ∈ Iinact, 0 ≤ |A i ⬝ᵥ (q₀ - p)| / (b i - A i ⬝ᵥ q₀) := fun i hi ↦
    div_nonneg (abs_nonneg _) (sub_pos.mpr (hq₀_lt i hi)).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := M⁻¹
  let z : ι → ℝ := q₀ + ε • (q₀ - p)
  have hzP : z ∈ P := by
    rw [Matrix.mem_halfspacePolyhedron_iff]
    intro i
    change A i ⬝ᵥ z ≤ b i
    rw [show A i ⬝ᵥ z = A i ⬝ᵥ q₀ + ε * (A i ⬝ᵥ q₀ - A i ⬝ᵥ p) by
      simp [z, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul]]
    by_cases hi : i ∈ Iact
    · have hq₀eq : A i ⬝ᵥ q₀ = b i := (Finset.mem_filter.mp hi).2 q₀ hq₀F
      have hpeq : A i ⬝ᵥ p = b i := hp_act i hi
      rw [hq₀eq, hpeq, sub_self, mul_zero, add_zero]
    · have hiB : i ∈ Iinact := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hsingle : |A i ⬝ᵥ (q₀ - p)| / (b i - A i ⬝ᵥ q₀) ≤ M := by
        have hle := Finset.single_le_sum hterm_nn hiB
        dsimp only [M]
        linarith
      have hmul : ε * |A i ⬝ᵥ (q₀ - p)| ≤ b i - A i ⬝ᵥ q₀ := by
        rw [inv_mul_le_iff₀ hM_pos]
        rw [div_le_iff₀ (sub_pos.mpr (hq₀_lt i hiB))] at hsingle
        linarith
      have habs : A i ⬝ᵥ q₀ - A i ⬝ᵥ p ≤ |A i ⬝ᵥ (q₀ - p)| := by
        rw [← dotProduct_sub]
        exact le_abs_self _
      nlinarith [inv_pos.mpr hM_pos]
  have hε : 0 < ε := inv_pos.mpr hM_pos
  refine hF.isExtreme.right_mem_of_mem_openSegment hzP hpP hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, by positivity, by positivity, by field_simp, ?_⟩
  simp only [z, smul_add, smul_sub, smul_smul]
  rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
    one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]

private lemma exposing_hyperplane_of_active_finset {m ι : Type*} [Fintype ι]
    (A : Matrix m ι ℝ) (b : m → ℝ) {F : Set (ι → ℝ)} (Iact : Finset m)
    (hF_eq : F = A.halfspacePolyhedron b ∩ {x | ∀ i ∈ Iact, A i ⬝ᵥ x = b i}) :
    (∀ x ∈ A.halfspacePolyhedron b,
        (fun j ↦ ∑ i ∈ Iact, A i j) ⬝ᵥ x ≤ ∑ i ∈ Iact, b i) ∧
      F = A.halfspacePolyhedron b ∩
        {x | (fun j ↦ ∑ i ∈ Iact, A i j) ⬝ᵥ x = ∑ i ∈ Iact, b i} := by
  have hsum_dot (x : ι → ℝ) :
      (fun j ↦ ∑ i ∈ Iact, A i j) ⬝ᵥ x = ∑ i ∈ Iact, A i ⬝ᵥ x := by
    simp only [dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  have hle : ∀ x ∈ A.halfspacePolyhedron b,
      (fun j ↦ ∑ i ∈ Iact, A i j) ⬝ᵥ x ≤ ∑ i ∈ Iact, b i := by
    intro x hx
    rw [hsum_dot]
    exact Finset.sum_le_sum fun i _ ↦ (Matrix.mem_halfspacePolyhedron_iff.mp hx) i
  refine ⟨hle, Subset.antisymm ?_ ?_⟩
  · intro x hx
    rw [hF_eq] at hx
    refine ⟨hx.1, ?_⟩
    rw [mem_ofPred_eq, hsum_dot]
    exact Finset.sum_congr rfl fun i hi ↦ hx.2 i hi
  · rintro x ⟨hxP, hxeq⟩
    rw [hF_eq]
    refine ⟨hxP, fun i hi ↦ ?_⟩
    rw [mem_ofPred_eq, hsum_dot] at hxeq
    exact (Finset.sum_eq_sum_iff_of_le fun j _ ↦
      (Matrix.mem_halfspacePolyhedron_iff.mp hxP) j).mp hxeq i hi

/-- Every nonempty convex face `F` of a finite-row matrix halfspace polyhedron
`A.halfspacePolyhedron b` is exposed by a valid hyperplane `c ⬝ᵥ x ≤ δ`. -/
theorem exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron
    {m ι : Type*} [Finite m] [Fintype ι]
    (A : Matrix m ι ℝ) (b : m → ℝ) {F : Set (ι → ℝ)}
    (hF : Set.IsConvexFace (A.halfspacePolyhedron b) F) (hFne : F.Nonempty) :
    ∃ (c : ι → ℝ) (δ : ℝ),
      (∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) ∧
        F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} := by
  obtain ⟨Iact, hIact⟩ :=
    exists_active_finset_eq_of_isConvexFace_halfspacePolyhedron A b hF hFne
  exact ⟨fun j ↦ ∑ i ∈ Iact, A i j, ∑ i ∈ Iact, b i,
    exposing_hyperplane_of_active_finset A b Iact hIact⟩

/-- Rational-matrix counterpart of `exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron`:
every nonempty convex face `F` of a rational halfspace polyhedron is exposed by a rational valid
inequality `(Rat.cast ∘ c) ⬝ᵥ x ≤ (δ : ℝ)`. -/
theorem exists_rat_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron
    {m ι : Type*} [Finite m] [Fintype ι]
    (A : Matrix m ι ℚ) (b : m → ℚ) {F : Set (ι → ℝ)}
    (hF : Set.IsConvexFace ((A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Rat.cast ∘ b)) F)
    (hFne : F.Nonempty) :
    ∃ (c : ι → ℚ) (δ : ℚ),
      (∀ x ∈ (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Rat.cast ∘ b),
        (Rat.cast ∘ c) ⬝ᵥ x ≤ (δ : ℝ)) ∧
        F = (A.map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Rat.cast ∘ b) ∩
          {x | (Rat.cast ∘ c) ⬝ᵥ x = (δ : ℝ)} := by
  obtain ⟨Iact, hIact⟩ := exists_active_finset_eq_of_isConvexFace_halfspacePolyhedron
    (A.map (Rat.cast : ℚ → ℝ)) (Rat.cast ∘ b) hF hFne
  refine ⟨fun j ↦ ∑ i ∈ Iact, A i j, ∑ i ∈ Iact, b i, ?_⟩
  have hcast_c :
      (Rat.cast ∘ fun j ↦ ∑ i ∈ Iact, A i j : ι → ℝ) =
        fun j ↦ ∑ i ∈ Iact, (A.map (Rat.cast : ℚ → ℝ)) i j := by
    ext j
    simp only [Function.comp_apply, Rat.cast_sum, Matrix.map_apply]
  have hcast_d : ((∑ i ∈ Iact, b i : ℚ) : ℝ) = ∑ i ∈ Iact, (Rat.cast ∘ b) i := by
    simp
  rw [hcast_c, hcast_d]
  exact exposing_hyperplane_of_active_finset (A.map (Rat.cast : ℚ → ℝ)) (Rat.cast ∘ b) Iact hIact

end PolyhedralFaceExposure

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma interior_unitStrip_fin_two :
    interior {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} = {x : Fin 2 → ℝ | 0 < x 0 ∧ x 0 < 1} := by
  let p₀ : StrongDual ℝ (Fin 2 → ℝ) := ContinuousLinearMap.proj 0
  have hp₀ : p₀ ≠ 0 := by
    intro h0
    have h1 : p₀ (fun _ ↦ (1 : ℝ)) = 0 := by simp [h0]
    simp [p₀] at h1
  have hstrip : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} =
      negSupportingHalfspace p₀ 0 ∩ p₀.supportingHalfspace 1 := by
    ext x
    simp [p₀, ContinuousLinearMap.mem_supportingHalfspace_iff]
  rw [hstrip, interior_inter, interior_negSupportingHalfspace hp₀ 0,
    ContinuousLinearMap.interior_supportingHalfspace hp₀ 1]
  ext x
  simp [p₀]

private lemma isLatticeFreeOn_unitStrip_fin_two :
    Optimization.LatticeFree.IsLatticeFreeOn (intPoints (Fin 2))
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
  rw [Optimization.LatticeFree.isLatticeFreeOn_iff, interior_unitStrip_fin_two, disjoint_left]
  rintro x ⟨hx0, hx1⟩ hxint
  obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxint 0
  have hz0 : (0 : ℤ) < z := by exact_mod_cast hz ▸ hx0
  have hz1 : z < (1 : ℤ) := by exact_mod_cast hz ▸ hx1
  omega

/-- Positive witness on `Fin 2 → ℝ`: the singleton `{![1, 1]}` is a non-exposed convex face of
the convex half-disk-and-square set `K = {x | x 0 ≤ 2 ∧ (max (1 - x 0) 0)^2 + (x 1)^2 ≤ 1}`, and
for the `ℤ²`-free strip `L = {x | 0 ≤ x 0 ∧ x 0 ≤ 1}`, `lClosure {L} K ≠ K` while
`lClosure {L} F = lClosure {L} K ∩ F`. -/
private theorem exists_nonExposed_convexFace_lClosure_witness_fin_two :
    ∃ (K F : Set (Fin 2 → ℝ)) (𝓛 : Set (Set (Fin 2 → ℝ))),
      Convex ℝ K ∧
      Set.IsConvexFace K F ∧
      ¬ IsExposed ℝ K F ∧
      (∀ L ∈ 𝓛, Optimization.LatticeFree.IsLatticeFreeOn (intPoints (Fin 2)) L) ∧
      lClosure 𝓛 K ≠ K ∧
      lClosure 𝓛 F = lClosure 𝓛 K ∩ F := by
  let K : Set (Fin 2 → ℝ) := {x | x 0 ≤ 2 ∧ (max (1 - x 0) 0) ^ 2 + (x 1) ^ 2 ≤ 1}
  let v : Fin 2 → ℝ := ![1, 1]
  let F : Set (Fin 2 → ℝ) := {v}
  let L : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hvK : v ∈ K := by
    simp [K, v]
  have hKconv : Convex ℝ K := by
    rintro x ⟨hx0, hxsq⟩ y ⟨hy0, hysq⟩ a b ha hb hab
    simp only [K, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, ?_⟩
    have hmax : max (1 - (a * x 0 + b * y 0)) 0 ≤
        a * max (1 - x 0) 0 + b * max (1 - y 0) 0 := by
      refine max_le ?_ (by positivity)
      have h1 : 1 - (a * x 0 + b * y 0) = a * (1 - x 0) + b * (1 - y 0) := by
        calc 1 - (a * x 0 + b * y 0) = (a + b) * 1 - (a * x 0 + b * y 0) := by rw [hab, one_mul]
          _ = a * (1 - x 0) + b * (1 - y 0) := by ring
      rw [h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hsq1 : (max (1 - (a * x 0 + b * y 0)) 0) ^ 2 ≤
        (a * max (1 - x 0) 0 + b * max (1 - y 0) 0) ^ 2 := by
      have hnn : 0 ≤ max (1 - (a * x 0 + b * y 0)) 0 := le_max_right _ _
      exact pow_le_pow_left₀ hnn hmax 2
    have hid : a * ((max (1 - x 0) 0) ^ 2 + (x 1) ^ 2) +
        b * ((max (1 - y 0) 0) ^ 2 + (y 1) ^ 2) -
        ((a * max (1 - x 0) 0 + b * max (1 - y 0) 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) =
        a * b * ((max (1 - x 0) 0 - max (1 - y 0) 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      calc a * ((max (1 - x 0) 0) ^ 2 + (x 1) ^ 2) +
            b * ((max (1 - y 0) 0) ^ 2 + (y 1) ^ 2) -
            ((a * max (1 - x 0) 0 + b * max (1 - y 0) 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)
          = (a + b) * (a * ((max (1 - x 0) 0) ^ 2 + (x 1) ^ 2) +
              b * ((max (1 - y 0) 0) ^ 2 + (y 1) ^ 2)) -
              ((a * max (1 - x 0) 0 + b * max (1 - y 0) 0) ^ 2 + (a * x 1 + b * y 1) ^ 2) := by
            rw [hab, one_mul]
        _ = a * b * ((max (1 - x 0) 0 - max (1 - y 0) 0) ^ 2 + (x 1 - y 1) ^ 2) := by ring
    have hnn : 0 ≤ a * b * ((max (1 - x 0) 0 - max (1 - y 0) 0) ^ 2 + (x 1 - y 1) ^ 2) := by
      positivity
    have hcomb : (a * max (1 - x 0) 0 + b * max (1 - y 0) 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 ≤
        a * ((max (1 - x 0) 0) ^ 2 + (x 1) ^ 2) + b * ((max (1 - y 0) 0) ^ 2 + (y 1) ^ 2) := by
      linarith
    have hbound : a * ((max (1 - x 0) 0) ^ 2 + (x 1) ^ 2) +
        b * ((max (1 - y 0) 0) ^ 2 + (y 1) ^ 2) ≤ 1 := by
      nlinarith
    exact (add_le_add_left hsq1 _).trans (hcomb.trans hbound)
  have hFface : Set.IsConvexFace K F := by
    rw [Set.isConvexFace_iff]
    refine ⟨convex_singleton v, singleton_subset_iff.mpr hvK, ?_⟩
    rintro x ⟨_hx0, hxsq⟩ y ⟨_hy0, hysq⟩ z hz ⟨a, b, ha, hb, hab, hmix⟩
    rw [mem_singleton_iff] at hz ⊢
    rw [hz] at hmix
    have hmix0 : a * x 0 + b * y 0 = 1 := by
      have := congrFun hmix 0
      simpa [v] using this
    have hmix1 : a * x 1 + b * y 1 = 1 := by
      have := congrFun hmix 1
      simpa [v] using this
    have hx1_le : x 1 ≤ 1 := by nlinarith [sq_nonneg (max (1 - x 0) 0)]
    have hy1_le : y 1 ≤ 1 := by nlinarith [sq_nonneg (max (1 - y 0) 0)]
    have hx1 : x 1 = 1 := by nlinarith
    have hmax_x : max (1 - x 0) 0 = 0 := by nlinarith [hx1, le_max_right (1 - x 0) 0]
    have hx0_ge : 1 ≤ x 0 := by linarith [le_max_left (1 - x 0) 0]
    have hy1 : y 1 = 1 := by nlinarith
    have hmax_y : max (1 - y 0) 0 = 0 := by nlinarith [hy1, le_max_right (1 - y 0) 0]
    have hy0_ge : 1 ≤ y 0 := by linarith [le_max_left (1 - y 0) 0]
    have hx0_eq : x 0 = 1 := by nlinarith
    ext i
    fin_cases i <;> simp [v, hx0_eq, hx1]
  have hnotExp : ¬ IsExposed ℝ K F := by
    intro hexp
    obtain ⟨ℓ, hℓ⟩ := hexp ⟨v, rfl⟩
    let c₀ : ℝ := ℓ ![1, 0]
    let c₁ : ℝ := ℓ ![0, 1]
    have hℓ_eval : ∀ z : Fin 2 → ℝ, ℓ z = c₀ * z 0 + c₁ * z 1 := by
      intro z
      have hz : z = z 0 • ![1, 0] + z 1 • ![0, 1] := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hz]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [c₀, c₁]
      ring
    have hmax_all : ∀ y ∈ K, ℓ y ≤ ℓ v := by
      intro y hy
      have hv_exp : v ∈ {x | x ∈ K ∧ ∀ y ∈ K, ℓ y ≤ ℓ x} := hℓ ▸ (rfl : v ∈ F)
      exact hv_exp.2 y hy
    have hw21 : ![2, 1] ∈ K := by
      simp [K, show (1 - (2 : ℝ)) ≤ 0 by norm_num]
    have hc₀_le : c₀ ≤ 0 := by
      have hle := hmax_all ![2, 1] hw21
      rw [hℓ_eval, hℓ_eval] at hle
      simp [v] at hle
      linarith
    have hc₀_ge : 0 ≤ c₀ := by
      by_contra hlt
      push Not at hlt
      let ε : ℝ := min 1 ((-c₀) / (2 * (|c₁| + 1)))
      have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) (by positivity))
      have hε_le1 : ε ≤ 1 := min_le_left _ _
      have hε_bound : ε ≤ (-c₀) / (2 * (|c₁| + 1)) := min_le_right _ _
      let y : Fin 2 → ℝ := ![1 - ε, 1 - ε ^ 2]
      have hyK : y ∈ K := by
        refine ⟨by simp [y]; linarith, ?_⟩
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [show max (1 - (1 - ε)) 0 = ε by simp [max_eq_left hε_pos.le]]
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ε]
      have hle := hmax_all y hyK
      rw [hℓ_eval, hℓ_eval] at hle
      simp only [y, v, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
      have hmul_ε : c₁ * ε ≤ |c₁| * ε := mul_le_mul_of_nonneg_right (le_abs_self _) hε_pos.le
      have hmul_abs : |c₁| * ε ≤ (-c₀) / 2 := by
        have h1 : ε * (|c₁| + 1) ≤ (-c₀) / 2 := by
          have := (le_div_iff₀ (by positivity : 0 < 2 * (|c₁| + 1))).mp hε_bound
          linarith
        nlinarith
      have hc_lin : c₀ + c₁ * ε < 0 := by linarith
      have hmul_pos : ε * (c₀ + c₁ * ε) < 0 := mul_neg_of_pos_of_neg hε_pos hc_lin
      linarith
    have hc₀_eq : c₀ = 0 := le_antisymm hc₀_le hc₀_ge
    have hw_mem : ![2, 1] ∈ {x | x ∈ K ∧ ∀ y ∈ K, ℓ y ≤ ℓ x} := by
      refine ⟨hw21, fun y hy ↦ ?_⟩
      have hvy := hmax_all y hy
      rw [hℓ_eval, hℓ_eval] at hvy ⊢
      simpa [v, hc₀_eq] using hvy
    rw [← hℓ] at hw_mem
    have h21 : (![2, 1] : Fin 2 → ℝ) = v := hw_mem
    have h0 := congrFun h21 0
    simp [v] at h0
  have htight : lClosure ({L} : Set (Set (Fin 2 → ℝ))) K ≠ K := by
    intro heq
    let q : Fin 2 → ℝ := ![1 / 2, 3 / 4]
    have hqK : q ∈ K := by
      refine ⟨by simp [q]; norm_num, ?_⟩
      simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
      norm_num
    have hq_cl : q ∈ lClosure ({L} : Set (Set (Fin 2 → ℝ))) K := heq.symm ▸ hqK
    rw [mem_lClosure_iff] at hq_cl
    have hq_red : q ∈ lReduction L K := hq_cl.2 L rfl
    have hhalf_conv : Convex ℝ {z : Fin 2 → ℝ | z 1 ≤ z 0} := by
      intro x hx y hy a b ha hb _
      simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      nlinarith
    have hsub : K \ interior L ⊆ {z : Fin 2 → ℝ | z 1 ≤ z 0} := by
      rintro z ⟨⟨hz0, hzsq⟩, hzint⟩
      rw [interior_unitStrip_fin_two, mem_ofPred_eq, not_and_or, not_lt, not_lt] at hzint
      rcases hzint with hz_le | hz_ge
      · have hmax_z : max (1 - z 0) 0 = 1 - z 0 := max_eq_left (by linarith)
        rw [hmax_z] at hzsq
        have hz0_eq : z 0 = 0 := by nlinarith [sq_nonneg (z 1)]
        have hz1_eq : z 1 = 0 := by nlinarith [hz0_eq]
        simp [mem_ofPred_eq, hz0_eq, hz1_eq]
      · have hz1_le : z 1 ≤ 1 := by nlinarith [sq_nonneg (max (1 - z 0) 0)]
        exact hz1_le.trans hz_ge
    have hq_le : q 1 ≤ q 0 := convexHull_min hsub hhalf_conv hq_red
    simp [q] at hq_le
    norm_num at hq_le
  exact ⟨K, F, {L}, hKconv, hFface, hnotExp, fun M hM ↦ hM ▸ isLatticeFreeOn_unitStrip_fin_two,
    htight, lClosure_convexFace {L} hKconv hFface⟩

/-- Sharpness witness on `Fin 2 → ℝ`: extremality of `F` in `K` cannot be dropped in
`lClosure_convexFace`. For `K = [0, 1]²`, `F = {1/2} × [0, 1]`, and the `ℤ²`-free strip
`L = [0, 1] × ℝ`, `F` is convex and `F ⊆ K`, yet `¬ IsExtreme ℝ K F` and
`lClosure {L} F ≠ lClosure {L} K ∩ F`. -/
theorem exists_convex_not_isExtreme_lClosure_ne_fin_two :
    ∃ (K F : Set (Fin 2 → ℝ)) (𝓛 : Set (Set (Fin 2 → ℝ))),
      Convex ℝ K ∧
      Convex ℝ F ∧
      F ⊆ K ∧
      ¬ IsExtreme ℝ K F ∧
      (∀ L ∈ 𝓛, Optimization.LatticeFree.IsLatticeFreeOn (intPoints (Fin 2)) L) ∧
      lClosure 𝓛 F ≠ lClosure 𝓛 K ∩ F := by
  let K : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let F : Set (Fin 2 → ℝ) := {x | x 0 = 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}
  let L : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    simp only [K, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hFconv : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    simp only [F, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by rw [hx.1, hy.1]; nlinarith, by nlinarith, by nlinarith⟩
  have hFK : F ⊆ K := fun _ ⟨h0, h1, h2⟩ ↦ ⟨by linarith, by linarith, h1, h2⟩
  have hnotExt : ¬ IsExtreme ℝ K F := by
    intro hext
    have h0K : (![0, 0] : Fin 2 → ℝ) ∈ K := by simp [K]
    have h1K : (![1, 0] : Fin 2 → ℝ) ∈ K := by simp [K]
    have hmidF : (![1 / 2, 0] : Fin 2 → ℝ) ∈ F := by simp [F]
    have hseg : (![1 / 2, 0] : Fin 2 → ℝ) ∈ openSegment ℝ ![0, 0] ![1, 0] := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i; fin_cases i <;> simp
    have h0F := hext.left_mem_of_mem_openSegment h0K h1K hmidF hseg
    simp [F] at h0F
  have hne : lClosure ({L} : Set (Set (Fin 2 → ℝ))) F ≠
      lClosure ({L} : Set (Set (Fin 2 → ℝ))) K ∩ F := by
    have hLF_empty : F \ interior L = ∅ := by
      rw [interior_unitStrip_fin_two, eq_empty_iff_forall_notMem]
      rintro x ⟨hxF, hxint⟩
      exact hxint ⟨by linarith [hxF.1], by linarith [hxF.1]⟩
    have hlclF : lClosure ({L} : Set (Set (Fin 2 → ℝ))) F = ∅ := by
      rw [lClosure_singleton_of_convex L hFconv, lReduction_def, hLF_empty, convexHull_empty]
    have hlclK : lClosure ({L} : Set (Set (Fin 2 → ℝ))) K = K := by
      rw [lClosure_singleton_of_convex L hKconv]
      refine Subset.antisymm (lReduction_subset_of_convex L hKconv) fun x hxK ↦ ?_
      let x₀ : Fin 2 → ℝ := ![0, x 1]
      let x₁ : Fin 2 → ℝ := ![1, x 1]
      have hx₀ : x₀ ∈ K \ interior L := by
        refine ⟨⟨le_rfl, zero_le_one, hxK.2.2.1, hxK.2.2.2⟩, ?_⟩
        rw [interior_unitStrip_fin_two]
        simp [x₀]
      have hx₁ : x₁ ∈ K \ interior L := by
        refine ⟨⟨zero_le_one, le_rfl, hxK.2.2.1, hxK.2.2.2⟩, ?_⟩
        rw [interior_unitStrip_fin_two]
        simp [x₁]
      have hx_eq : x = (1 - x 0) • x₀ + x 0 • x₁ := by
        ext i; fin_cases i
        · simp [x₀, x₁]
        · simp [x₀, x₁]; ring
      rw [hx_eq]
      exact (convex_lReduction L K) (sdiff_interior_subset_lReduction L K hx₀)
        (sdiff_interior_subset_lReduction L K hx₁) (sub_nonneg.mpr hxK.2.1) hxK.1 (by ring)
    intro heq
    rw [hlclF, hlclK, inter_eq_right.mpr hFK] at heq
    have hmem : (![1 / 2, 0] : Fin 2 → ℝ) ∈ (∅ : Set (Fin 2 → ℝ)) := heq ▸ (by simp [F])
    exact hmem
  exact ⟨K, F, {L}, hKconv, hFconv, hFK, hnotExt,
    fun M hM ↦ hM ▸ isLatticeFreeOn_unitStrip_fin_two, hne⟩

end Witnesses

end PaperLib.Optimization.CuttingPlanes
