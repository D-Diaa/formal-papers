module

public import PaperLib.Probability.AncestralGraph.Basic
public import PaperLib.Probability.AncestralGraph.Defs

/-!
# Marginalization of Ancestral Graphs, Inducing Paths, and Maximality

Theory of latent-variable marginalization for directed ancestral graphs and ternary conditional
independence models over arbitrary vertex types `V : Type*`, establishing graphoid closure of
marginalized independence relations, inducing paths relative to a marginalized set `M`,
preservation of strict ancestry and ancestrality under marginalization, loop-erasure and
concatenation of relative inducing paths, and automatic maximality of marginalized ancestral graphs.

## Main declarations

- `ProbabilityTheory.marginalizeIndep`,
  `ProbabilityTheory.IsSemiGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsCompositionalGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsDisjointSemiGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsDisjointGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsDisjointCompositionalGraphoid.marginalizeIndep`,
  `ProbabilityTheory.IsSingletonTransitive.marginalizeIndep`
- `ProbabilityTheory.DirectedMixedGraph.IsInducingPathRel`,
  `ProbabilityTheory.DirectedMixedGraph.IsInducingPathRel.reverse`,
  `ProbabilityTheory.DirectedMixedGraph.isInducingPathRel_empty_iff`,
  `ProbabilityTheory.DirectedMixedGraph.isInducingPathRel_toWalk`,
  `ProbabilityTheory.DirectedMixedGraph.marginalize`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.marginalize_skeleton_adj`,
  `ProbabilityTheory.DirectedMixedGraph.marginalize_hasHead_iff`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.ancestors_marginalize_iff`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isAncestral_marginalize`
- `ProbabilityTheory.DirectedMixedGraph.IsAncestral.hasHead_start_of_isInducingPathRel`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.hasHead_end_of_isInducingPathRel`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.exists_isInducingPathRel_of_interior_mem`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.exists_isInducingPathRel_of_append`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isMaximal_marginalize`
-/

@[expose] public section

open Function Relation

namespace ProbabilityTheory

/-! ### 1. Marginalization of Ternary Independence Relations and Graphoid Closure -/

section MarginalizeIndep

variable {V : Type*}

/-- Marginalization of a ternary conditional independence relation `J` over a latent vertex set
`M : Set V`, restricting arguments to subsets of the observed vertex subtype `↥Mᶜ`. -/
def marginalizeIndep (J : Set V → Set V → Set V → Prop) (M : Set V)
    (A B C : Set (↥Mᶜ)) : Prop :=
  J (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C)

lemma marginalizeIndep_def (J : Set V → Set V → Set V → Prop) (M : Set V)
    (A B C : Set (↥Mᶜ)) :
    marginalizeIndep J M A B C =
      J (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) := rfl

@[simp, grind =] theorem marginalizeIndep_iff {J : Set V → Set V → Set V → Prop} {M : Set V}
    {A B C : Set (↥Mᶜ)} :
    marginalizeIndep J M A B C ↔
      J (Subtype.val '' A) (Subtype.val '' B) (Subtype.val '' C) := .rfl

/-- Marginalizing an unrestricted semi-graphoid over `M` yields a semi-graphoid on `↥Mᶜ`. -/
theorem IsSemiGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsSemiGraphoid J) (M : Set V) : IsSemiGraphoid (marginalizeIndep J M) := by
  rw [isSemiGraphoid_iff]
  refine ⟨fun A C ↦ by
      simpa [marginalizeIndep_iff] using hJ.1 (Subtype.val '' A) (Subtype.val '' C),
    fun _ _ _ h ↦ hJ.symm h,
    fun A B D C h ↦ ?_,
    fun A B D C h ↦ ?_,
    fun A B D C h₁ h₂ ↦ ?_⟩
  · rw [marginalizeIndep_iff, Set.image_union] at h
    exact hJ.decomp h
  · rw [marginalizeIndep_iff, Set.image_union] at h ⊢
    exact hJ.weak_union h
  · rw [marginalizeIndep_iff, Set.image_union] at h₂ ⊢
    exact hJ.contraction h₁ h₂

/-- Marginalizing an unrestricted graphoid over `M` yields a graphoid on `↥Mᶜ`. -/
theorem IsGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsGraphoid J) (M : Set V) : IsGraphoid (marginalizeIndep J M) := by
  rw [isGraphoid_iff]
  refine ⟨hJ.isSemiGraphoid.marginalizeIndep M, fun A B D C hBD h₁ h₂ ↦ ?_⟩
  rw [marginalizeIndep_iff, Set.image_union] at h₁ h₂ ⊢
  exact hJ.intersection (Set.disjoint_image_of_injective Subtype.val_injective hBD) h₁ h₂

/-- Marginalizing an unrestricted compositional graphoid over `M` yields a compositional graphoid
on `↥Mᶜ`. -/
theorem IsCompositionalGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsCompositionalGraphoid J) (M : Set V) :
    IsCompositionalGraphoid (marginalizeIndep J M) := by
  rw [isCompositionalGraphoid_iff]
  refine ⟨hJ.isGraphoid.marginalizeIndep M, fun A B D C h₁ h₂ ↦ ?_⟩
  rw [marginalizeIndep_iff, Set.image_union]
  exact hJ.composition h₁ h₂

/-- Marginalizing a disjoint-subset semi-graphoid over `M` yields a disjoint-subset semi-graphoid
on `↥Mᶜ`. -/
theorem IsDisjointSemiGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsDisjointSemiGraphoid J) (M : Set V) :
    IsDisjointSemiGraphoid (marginalizeIndep J M) := by
  have hinj := @Set.disjoint_image_of_injective (↥Mᶜ) V Subtype.val Subtype.val_injective
  rw [isDisjointSemiGraphoid_iff]
  refine ⟨fun A C hAC ↦ ?_, fun A B C hAB hAC hBC h ↦ ?_,
    fun A B D C hABD hAC hBDC h ↦ ?_,
    fun A B D C hABD hAC hBDC hBD h ↦ ?_,
    fun A B D C hABD hAC hBDC hBD h₁ h₂ ↦ ?_⟩
  · simpa [marginalizeIndep_iff] using hJ.1 (hinj hAC)
  · exact hJ.2.1 (hinj hAB) (hinj hAC) (hinj hBC) h
  · have hABD' := hinj hABD; have hBDC' := hinj hBDC
    rw [Set.image_union] at hABD' hBDC'
    rw [marginalizeIndep_iff, Set.image_union] at h
    exact hJ.2.2.1 hABD' (hinj hAC) hBDC' h
  · have hABD' := hinj hABD; have hBDC' := hinj hBDC
    rw [Set.image_union] at hABD' hBDC'
    rw [marginalizeIndep_iff, Set.image_union] at h ⊢
    exact hJ.2.2.2.1 hABD' (hinj hAC) hBDC' (hinj hBD) h
  · have hABD' := hinj hABD; have hBDC' := hinj hBDC
    rw [Set.image_union] at hABD' hBDC'
    rw [marginalizeIndep_iff, Set.image_union] at h₂ ⊢
    exact hJ.2.2.2.2 hABD' (hinj hAC) hBDC' (hinj hBD) h₁ h₂

/-- Marginalizing a disjoint-subset graphoid over `M` yields a disjoint-subset graphoid on `↥Mᶜ`. -/
theorem IsDisjointGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsDisjointGraphoid J) (M : Set V) :
    IsDisjointGraphoid (marginalizeIndep J M) := by
  have hinj := @Set.disjoint_image_of_injective (↥Mᶜ) V Subtype.val Subtype.val_injective
  rw [isDisjointGraphoid_iff]
  refine ⟨hJ.1.marginalizeIndep M, fun A B D C hABD hAC hBDC hBD h₁ h₂ ↦ ?_⟩
  have hABD' := hinj hABD; have hBDC' := hinj hBDC
  rw [Set.image_union] at hABD' hBDC'
  rw [marginalizeIndep_iff, Set.image_union] at h₁ h₂ ⊢
  exact hJ.2 hABD' (hinj hAC) hBDC' (hinj hBD) h₁ h₂

/-- Marginalizing a disjoint-subset compositional graphoid over `M` yields a disjoint-subset
compositional graphoid on `↥Mᶜ`. -/
theorem IsDisjointCompositionalGraphoid.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsDisjointCompositionalGraphoid J) (M : Set V) :
    IsDisjointCompositionalGraphoid (marginalizeIndep J M) := by
  have hinj := @Set.disjoint_image_of_injective (↥Mᶜ) V Subtype.val Subtype.val_injective
  rw [isDisjointCompositionalGraphoid_iff]
  refine ⟨hJ.1.marginalizeIndep M, fun A B D C hABD hAC hBDC hBD h₁ h₂ ↦ ?_⟩
  have hABD' := hinj hABD; have hBDC' := hinj hBDC
  rw [Set.image_union] at hABD' hBDC'
  rw [marginalizeIndep_iff, Set.image_union]
  exact hJ.2 hABD' (hinj hAC) hBDC' (hinj hBD) h₁ h₂

/-- Marginalizing a singleton-transitive independence relation over `M` preserves
singleton-transitivity on `↥Mᶜ`. -/
theorem IsSingletonTransitive.marginalizeIndep {J : Set V → Set V → Set V → Prop}
    (hJ : IsSingletonTransitive J) (M : Set V) :
    IsSingletonTransitive (marginalizeIndep J M) := by
  rw [isSingletonTransitive_iff]
  intro i j k C hij hik hjk hiC hjC hkC h₁ h₂
  rw [marginalizeIndep_iff, Set.image_singleton, Set.image_singleton] at h₁ h₂ ⊢
  rw [marginalizeIndep_iff, Set.image_singleton, Set.image_singleton]
  rw [Set.image_insert_eq] at h₂
  exact hJ (Subtype.val_injective.ne hij) (Subtype.val_injective.ne hik)
    (Subtype.val_injective.ne hjk) (Subtype.val_injective.mem_set_image.not.mpr hiC)
    (Subtype.val_injective.mem_set_image.not.mpr hjC)
    (Subtype.val_injective.mem_set_image.not.mpr hkC) h₁ h₂

end MarginalizeIndep

/-! ### 2. Inducing Paths Relative to Latent Sets, Marginalized Graphs, and Ancestry -/

namespace DirectedMixedGraph

section MarginalizeDefsAndAncestry

variable {V : Type*}

/-- An *inducing path relative to `M`* between `u` and `v` in `G` is a simple path `p` of length
`≥ 1` in `G.skeleton` whose every interior vertex outside `M` is a collider on `p` and whose every
interior collider lies in `G.ancestors u ∪ G.ancestors v`. -/
def IsInducingPathRel (G : DirectedMixedGraph V) (M : Set V) {u v : V}
    (p : G.skeleton.Walk u v) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
    (p.getVert (k + 1) ∉ M → G.IsCollider (p.getVert k) (p.getVert (k + 1)) (p.getVert (k + 2))) ∧
    ((G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
        G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
      p.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v)

lemma isInducingPathRel_def (G : DirectedMixedGraph V) (M : Set V) {u v : V}
    (p : G.skeleton.Walk u v) :
    G.IsInducingPathRel M p = (p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
      (p.getVert (k + 1) ∉ M →
        G.IsCollider (p.getVert k) (p.getVert (k + 1)) (p.getVert (k + 2))) ∧
      ((G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v)) := rfl

@[simp, grind =] theorem isInducingPathRel_iff {G : DirectedMixedGraph V} {M : Set V} {u v : V}
    {p : G.skeleton.Walk u v} :
    G.IsInducingPathRel M p ↔ p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
      (p.getVert (k + 1) ∉ M →
        G.IsCollider (p.getVert k) (p.getVert (k + 1)) (p.getVert (k + 2))) ∧
      ((G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v) := .rfl

private lemma path_getVert_ne' {H : SimpleGraph V} {a b : V} {p : H.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hne : i ≠ j) :
    p.getVert i ≠ p.getVert j := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact hi)
    (by rw [Set.mem_ofPred_eq]; exact hj) heq)

/-- Reversing an inducing path relative to `M` yields an inducing path relative to `M`. -/
theorem IsInducingPathRel.reverse {G : DirectedMixedGraph V} {M : Set V} {u v : V}
    {p : G.skeleton.Walk u v} (hp : G.IsInducingPathRel M p) :
    G.IsInducingPathRel M p.reverse := by
  refine ⟨hp.1.reverse, by simpa using hp.2.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : p.reverse.getVert k = p.getVert (p.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : p.reverse.getVert (k + 1) = p.getVert (p.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse p (k + 2)]
  obtain ⟨hcol, hanc⟩ := hp.2.2 (p.length - (k + 2)) (by omega)
  refine ⟨fun hnotM ↦ ?_, fun hh ↦ ?_⟩
  · obtain ⟨hh1, hh2, hne⟩ := hcol hnotM
    exact ⟨hh2, hh1, hne.symm⟩
  ·exact (hanc ⟨hh.2, hh.1⟩).symm

/-- Inducing paths relative to `∅` coincide with ordinary inducing paths `G.IsInducingPath`. -/
theorem isInducingPathRel_empty_iff {G : DirectedMixedGraph V} {u v : V}
    {p : G.skeleton.Walk u v} :
    G.IsInducingPathRel ∅ p ↔ G.IsInducingPath p := by
  rw [isInducingPathRel_iff, isInducingPath_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ forall_congr' fun k ↦
    imp_congr_right fun hk ↦ ⟨fun ⟨hcol, hanc⟩ ↦ ?_, fun ⟨hh1, hh2, hanc⟩ ↦ ?_⟩
  · obtain ⟨hh1, hh2, -⟩ := hcol (Set.notMem_empty _)
    exact ⟨hh1, hh2, hanc ⟨hh1, hh2⟩⟩
  · exact ⟨fun _ ↦ ⟨hh1, hh2, path_getVert_ne' hp (by omega) (by omega) (by omega)⟩,
      fun _ ↦ hanc⟩

/-- Every skeleton edge `G.skeleton.Adj u v` defines a length-1 inducing path relative to any `M`.
-/
theorem isInducingPathRel_toWalk {G : DirectedMixedGraph V} (M : Set V) {u v : V}
    (hadj : G.skeleton.Adj u v) : G.IsInducingPathRel M hadj.toWalk :=
  ⟨SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]), le_rfl,
    fun _ hk ↦ by simp at hk⟩

/-- The *marginalized directed mixed graph* `G.marginalize M` on `↥Mᶜ`, placing a directed arrow
`u → v` when `u ≠ v` are joined by an inducing path relative to `M` with `u ∈ an_G(v)` and
`v ∉ an_G(u)`, and a bidirected arc `u ↔ v` when neither endpoint is an ancestor of the other. -/
def marginalize (G : DirectedMixedGraph V) (M : Set V) : DirectedMixedGraph (↥Mᶜ) where
  toDigraph := ⟨fun u v ↦ u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
    u.1 ∈ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1⟩
  arc :=
    { Adj u v := u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
        u.1 ∉ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1
      symm := ⟨fun _ _ ⟨hne, ⟨p, hp⟩, h1, h2⟩ ↦ ⟨hne.symm, ⟨p.reverse, hp.reverse⟩, h2, h1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  loopless_arrow _ h := h.1 rfl
  antisymm_arrow _ _ h₁ h₂ := h₁.2.2.2 h₂.2.2.1
  disjoint_arrow_arc _ _ h₁ h₂ := h₂.2.2.1 h₁.2.2.1

lemma marginalize_def (G : DirectedMixedGraph V) (M : Set V) :
    G.marginalize M =
      { toDigraph := ⟨fun u v ↦ u ≠ v ∧
          (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
          u.1 ∈ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1⟩
        arc :=
          { Adj := fun u v ↦ u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
              u.1 ∉ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1
            symm := ⟨fun _ _ ⟨hne, ⟨p, hp⟩, h1, h2⟩ ↦
              ⟨hne.symm, ⟨p.reverse, hp.reverse⟩, h2, h1⟩⟩
            loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
        loopless_arrow := fun _ h ↦ h.1 rfl
        antisymm_arrow := fun _ _ h₁ h₂ ↦ h₁.2.2.2 h₂.2.2.1
        disjoint_arrow_arc := fun _ _ h₁ h₂ ↦ h₂.2.2.1 h₁.2.2.1 } := rfl

@[simp, grind =] theorem marginalize_arrow (G : DirectedMixedGraph V) (M : Set V)
    (u v : ↥Mᶜ) :
    (G.marginalize M).arrow u v ↔
      u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
        u.1 ∈ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1 := .rfl

@[simp, grind =] theorem marginalize_arc_adj (G : DirectedMixedGraph V) (M : Set V)
    (u v : ↥Mᶜ) :
    (G.marginalize M).arc.Adj u v ↔
      u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
        u.1 ∉ G.ancestors v.1 ∧ v.1 ∉ G.ancestors u.1 := .rfl

/-- On an ancestral graph `G`, `u` and `v` are adjacent in `(G.marginalize M).skeleton` iff `u ≠ v`
and there exists an inducing path relative to `M` between `u.1` and `v.1` in `G`. -/
theorem IsAncestral.marginalize_skeleton_adj {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (M : Set V) (u v : ↥Mᶜ) :
    (G.marginalize M).skeleton.Adj u v ↔
      u ≠ v ∧ ∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p := by
  simp only [skeleton_adj, marginalize_arrow, marginalize_arc_adj]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ ⟨h1.1, h1.2.1⟩) fun h' ↦ h'.elim
    (fun h2 ↦ ⟨h2.1.symm, let ⟨p, hp⟩ := h2.2.1; ⟨p.reverse, hp.reverse⟩⟩)
    (fun h3 ↦ ⟨h3.1, h3.2.1⟩), fun ⟨hne, p, hp⟩ ↦ ?_⟩
  by_cases huv : u.1 ∈ G.ancestors v.1
  · have hnvu : v.1 ∉ G.ancestors u.1 := fun hvu ↦ hG.1 u.1 (huv.trans hvu)
    exact .inl ⟨hne, ⟨p, hp⟩, huv, hnvu⟩
  · by_cases hvu : v.1 ∈ G.ancestors u.1
    · exact .inr (.inl ⟨hne.symm, ⟨p.reverse, hp.reverse⟩, hvu, huv⟩)
    · exact .inr (.inr ⟨hne, ⟨p, hp⟩, huv, hvu⟩)

/-- Characterization of `(G.marginalize M).HasHead u v`: `u ≠ v`, an inducing path relative to `M`
exists between `u.1` and `v.1`, and `v.1 ∉ G.ancestors u.1`. -/
theorem marginalize_hasHead_iff (G : DirectedMixedGraph V) (M : Set V) (u v : ↥Mᶜ) :
    (G.marginalize M).HasHead u v ↔
      u ≠ v ∧ (∃ p : G.skeleton.Walk u.1 v.1, G.IsInducingPathRel M p) ∧
        v.1 ∉ G.ancestors u.1 := by
  simp only [hasHead_iff, marginalize_arrow, marginalize_arc_adj]
  tauto

private lemma exists_directed_walk_of_transGen {G : DirectedMixedGraph V} {u v : V}
    (h : TransGen G.arrow u v) :
    ∃ δ : G.skeleton.Walk u v, 1 ≤ δ.length ∧
      ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1)) := by
  induction h using TransGen.head_induction_on with
  | @single x hxy =>
    refine ⟨.cons (G.skeleton_adj x v |>.mpr (.inl hxy)) .nil, le_rfl, fun k hk ↦ ?_⟩
    change k < 1 at hk; obtain rfl : k = 0 := by omega
    simpa using hxy
  | @head x y hxy _ ih =>
    obtain ⟨δ, hlen, hdir⟩ := ih
    refine ⟨.cons (G.skeleton_adj x y |>.mpr (.inl hxy)) δ, by simp, fun k hk ↦ ?_⟩
    cases k with
    | zero => simpa using hxy
    | succ k' => change k' + 1 < δ.length + 1 at hk; exact hdir k' (by omega)

private lemma transGen_of_directed_walk {G : DirectedMixedGraph V} {u v : V}
    {δ : G.skeleton.Walk u v} (hdir : ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1))) :
    ∀ d : ℕ, ∀ i j : ℕ, j - i = d → i < j → j ≤ δ.length →
      TransGen G.arrow (δ.getVert i) (δ.getVert j)
  | 0, _, _, hd, hij, _ => by omega
  | d + 1, i, j, hd, hij, hj => by
    have hstep := hdir i (lt_of_lt_of_le hij hj)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hlt
    · exact .single hstep
    · exact .head hstep (transGen_of_directed_walk hdir d (i + 1) j (by omega) hlt hj)

private lemma isPath_of_directed_walk {G : DirectedMixedGraph V} (hG : G.IsAcyclic) {u v : V}
    {δ : G.skeleton.Walk u v} (hdir : ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1))) :
    δ.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ δ.length := by have := δ.length_support; omega
  have hj' : j ≤ δ.length := by have := δ.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (hG (δ.getVert i) (heq ▸ transGen_of_directed_walk hdir (j - i) i j rfl hlt hj')).elim
  · rfl
  · exact (hG (δ.getVert j)
      (heq.symm ▸ transGen_of_directed_walk hdir (i - j) j i rfl hgt hi')).elim

/-- **Ancestry preservation under marginalization**: in an ancestral graph `G`, `u` is a strict
ancestor of `v` in `G.marginalize M` if and only if `u.1` is a strict ancestor of `v.1` in `G`. -/
theorem IsAncestral.ancestors_marginalize_iff {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (M : Set V) (u v : ↥Mᶜ) :
    u ∈ (G.marginalize M).ancestors v ↔ u.1 ∈ G.ancestors v.1 := by
  simp only [mem_ancestors_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single harr => exact harr.2.2.1
    | tail _ harr ih => exact ih.trans harr.2.2.1
  · obtain ⟨δ, hlen, hdir⟩ := exists_directed_walk_of_transGen h
    suffices ∀ n : ℕ, ∀ (x y : ↥Mᶜ) (δ : G.skeleton.Walk x.1 y.1),
        δ.length = n → 1 ≤ δ.length →
        (∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1))) →
        TransGen (G.marginalize M).arrow x y from this δ.length u v δ rfl hlen hdir
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x y δ hn hpos hδ
      classical
      have hex : ∃ j : ℕ, 0 < j ∧ j ≤ δ.length ∧ δ.getVert j ∉ M :=
        ⟨δ.length, hpos, le_rfl, δ.getVert_length.symm ▸ y.2⟩
      let j := Nat.find hex
      obtain ⟨hj_pos, hj_le, hj_notM⟩ := Nat.find_spec hex
      let z : ↥Mᶜ := ⟨δ.getVert j, hj_notM⟩
      have hpath_δ : δ.IsPath := isPath_of_directed_walk hG.1 hδ
      have hx_anc_z : x.1 ∈ G.ancestors z.1 := by
        simpa [z] using transGen_of_directed_walk hδ j 0 j (Nat.sub_zero j) hj_pos hj_le
      have hz_not_anc_x : z.1 ∉ G.ancestors x.1 := fun hzx ↦ hG.1 x.1 (hx_anc_z.trans hzx)
      have hxz_ne : x ≠ z := fun heq ↦ hG.1 x.1 (heq ▸ hx_anc_z)
      have hp_ind : G.IsInducingPathRel M (δ.take j) := by
        refine ⟨hpath_δ.take j, by simp; omega, fun k hk ↦ ?_⟩
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hj_le] at hk
        simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ j),
          Nat.min_eq_right (by omega : k + 1 ≤ j), Nat.min_eq_right (by omega : k + 2 ≤ j)]
        refine ⟨fun hnotM ↦ (Nat.find_min hex hk ⟨by omega, by omega, hnotM⟩).elim,
          fun ⟨_, hh2⟩ ↦ (not_hasHead_of_arrow (hδ (k + 1) (by omega)) hh2).elim⟩
      have harr_xz : (G.marginalize M).arrow x z :=
        ⟨hxz_ne, ⟨δ.take j, hp_ind⟩, hx_anc_z, hz_not_anc_x⟩
      rcases eq_or_lt_of_le hj_le with hj_eq | hj_lt
      · have hzy : z = y := Subtype.ext (by
          change δ.getVert (Nat.find hex) = y.1; rw [hj_eq, δ.getVert_length])
        exact hzy ▸ .single harr_xz
      · let δ' : G.skeleton.Walk z.1 y.1 := δ.drop j
        have htr_zy : TransGen (G.marginalize M).arrow z y := by
          refine ih δ'.length (by simp [δ', SimpleGraph.Walk.drop_length]; omega) z y δ' rfl
            (by simp [δ', SimpleGraph.Walk.drop_length]; omega) fun k hk ↦ ?_
          rw [SimpleGraph.Walk.drop_length] at hk
          simp only [δ', SimpleGraph.Walk.drop_getVert, show j + (k + 1) = j + k + 1 by omega]
          exact hδ (j + k) (by omega)
        exact .head harr_xz htr_zy

/-- **Ancestrality of marginalized graphs**: for any ancestral graph `G` and vertex subset `M`,
`G.marginalize M` is an ancestral graph on `↥Mᶜ`. -/
theorem IsAncestral.isAncestral_marginalize {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (M : Set V) : (G.marginalize M).IsAncestral := by
  refine ⟨fun u hu ↦ hG.1 u.1 ((hG.ancestors_marginalize_iff M u u).mp hu),
    fun u v harc huv ↦ harc.2.2.1 ((hG.ancestors_marginalize_iff M u v).mp huv)⟩

end MarginalizeDefsAndAncestry

/-! ### 3. Inducing-Walk Loop Erasure, Maximality, and Marginalization Separation -/

section MarginalizeSeparation

variable {V : Type*}

private lemma getVert_append_left' {H : SimpleGraph V} {a x b : V} (p : H.Walk a x)
    (q : H.Walk x b) {i : ℕ} (hi : i ≤ p.length) :
    (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_right' {H : SimpleGraph V} {a x b : V} (p : H.Walk a x)
    (q : H.Walk x b) {i : ℕ} (hi : p.length ≤ i) :
    (p.append q).getVert i = q.getVert (i - p.length) := by
  have hnot : ¬ i < p.length := not_lt_of_ge hi
  simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]

private lemma exists_lt_getVert_eq_of_not_isPath' {H : SimpleGraph V} {a b : V} {p : H.Walk a b}
    (hnot : ¬ p.IsPath) : ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hno i j hlt hj' heq).elim, rfl, (hno j i hgt hi' heq.symm).elim]

private def IsInducingWalkRel (G : DirectedMixedGraph V) (M : Set V) {u v : V}
    (w : G.skeleton.Walk u v) : Prop :=
  1 ≤ w.length ∧ ∀ k : ℕ, k + 1 < w.length →
    (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∈ M) ∧
    ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v)

private lemma IsInducingPathRel.isInducingWalkRel {G : DirectedMixedGraph V} {M : Set V} {u v : V}
    {p : G.skeleton.Walk u v} (hp : G.IsInducingPathRel M p) : G.IsInducingWalkRel M p :=
  ⟨hp.2.1, fun k hk ↦ ⟨fun hnc ↦ by
      by_contra hnotM
      obtain ⟨hh1, hh2, -⟩ := (hp.2.2 k hk).1 hnotM
      exact hnc ⟨hh1, hh2⟩,
    (hp.2.2 k hk).2⟩⟩

private lemma head_prop_ancestors {G : DirectedMixedGraph V} {S : Set V}
    (hS : G.IsAncestralSet S) {a b : V} {w : G.skeleton.Walk a b}
    (hcol : ∀ k : ℕ, k + 1 < w.length →
      (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        w.getVert (k + 1) ∈ S) :
    ∀ d : ℕ, ∀ s j : ℕ, j - s = d → 0 < s → s < j → j ≤ w.length →
      G.HasHead (w.getVert (s - 1)) (w.getVert s) →
      (TransGen G.arrow (w.getVert s) (w.getVert j) ∨
        (ReflTransGen G.arrow (w.getVert s) (w.getVert (j - 1)) ∧
          G.HasHead (w.getVert (j - 1)) (w.getVert j))) ∨
      w.getVert s ∈ S
  | 0, _, _, hd, _, hsj, _, _ => by omega
  | d + 1, s, j, hd, hs, hsj, hj, hprev => by
    have hadj := w.adj_getVert_succ (lt_of_lt_of_le hsj hj)
    by_cases hbwd : G.HasHead (w.getVert (s + 1)) (w.getVert s)
    · have hc := hcol (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hc
      exact .inr (hc ⟨hprev, hbwd⟩)
    · have hfwd : G.arrow (w.getVert s) (w.getVert (s + 1)) :=
        arrow_of_skeleton_adj_of_not_hasHead hadj.symm hbwd
      rcases eq_or_lt_of_le (by omega : s + 1 ≤ j) with heq | hlt
      · exact .inl (.inl (.single (heq ▸ hfwd)))
      · rcases head_prop_ancestors hS hcol d (s + 1) j (by omega) (by omega) hlt hj
            (.inl hfwd) with (htr | ⟨hrtg, hlast⟩) | hmem
        exacts [.inl (.inl (.head hfwd htr)), .inl (.inr ⟨.head hfwd hrtg, hlast⟩),
          .inr (hS hfwd hmem)]

private lemma isAncestralSet_ancestors_union (G : DirectedMixedGraph V) (u v : V) :
    G.IsAncestralSet (G.ancestors u ∪ G.ancestors v) :=
  fun _ _ harr hmem ↦ hmem.elim (fun hu ↦ .inl (.head harr hu)) (fun hv ↦ .inr (.head harr hv))

private lemma exists_isInducingPathRel_of_isInducingWalkRel {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {u v : V} (hne : u ≠ v) (huM : u ∉ M) (hvM : v ∉ M)
    {w : G.skeleton.Walk u v} (hw : G.IsInducingWalkRel M w) :
    ∃ p : G.skeleton.Walk u v, G.IsInducingPathRel M p ∧
      (G.HasHead (w.getVert 1) u → G.HasHead (p.getVert 1) u) ∧
      (G.HasHead (w.getVert (w.length - 1)) v → G.HasHead (p.getVert (p.length - 1)) v) := by
  suffices ∀ n : ℕ, ∀ (w : G.skeleton.Walk u v), w.length = n → G.IsInducingWalkRel M w →
      ∃ p : G.skeleton.Walk u v, G.IsInducingPathRel M p ∧
        (G.HasHead (w.getVert 1) u → G.HasHead (p.getVert 1) u) ∧
        (G.HasHead (w.getVert (w.length - 1)) v → G.HasHead (p.getVert (p.length - 1)) v) from
    this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    by_cases hpath : w.IsPath
    · refine ⟨w, ⟨hpath, hw.1, fun k hk ↦ ⟨fun hnotM ↦ ?_, (hw.2 k hk).2⟩⟩, id, id⟩
      have hh : G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1)) := by
        by_contra hnc; exact hnotM ((hw.2 k hk).1 hnc)
      exact ⟨hh.1, hh.2, path_getVert_ne' hpath (by omega) (by omega) (by omega)⟩
    obtain ⟨i, j, hij, hjle, hxeq⟩ := exists_lt_getVert_eq_of_not_isPath' hpath
    let q_right : G.skeleton.Walk (w.getVert i) v := (w.drop j).copy hxeq.symm rfl
    let w' : G.skeleton.Walk u v := (w.take i).append q_right
    have hw'_len_eq : w'.length = i + (w.length - j) := by
      simp only [w', q_right, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length,
        Nat.min_eq_left (by omega : i ≤ w.length)]
    have hw'_pos : 1 ≤ w'.length := by
      by_contra h0
      have hi0 : i = 0 := by omega
      have hjw : j = w.length := by omega
      have huv : u = v := by
        have := hxeq; rw [hi0, hjw, w.getVert_zero, w.getVert_length] at this; exact this
      exact hne huv
    have hw'_ind : G.IsInducingWalkRel M w' := by
      refine ⟨hw'_pos, fun k hk ↦ ?_⟩
      rcases lt_trichotomy (k + 1) i with hlt | heq | hgt
      · have h0 : w'.getVert k = w.getVert k := by
          rw [getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ i)]
        have h1 : w'.getVert (k + 1) = w.getVert (k + 1) := by
          rw [getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k + 1 ≤ i)]
        have h2 : w'.getVert (k + 2) = w.getVert (k + 2) := by
          rw [getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k + 2 ≤ i)]
        rw [h0, h1, h2]; exact hw.2 k (by omega)
      · have hi_pos : 0 < i := by omega
        have hj_lt : j < w.length := by omega
        have h0 : w'.getVert k = w.getVert (i - 1) := by
          rw [show k = i - 1 by omega,
            getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i - 1 ≤ i)]
        have h1 : w'.getVert (k + 1) = w.getVert i := by
          rw [heq,
            getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right le_rfl]
        have h2 : w'.getVert (k + 2) = w.getVert (j + 1) := by
          rw [show k + 2 = (w.take i).length + 1 by
              simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega,
            getVert_append_right' _ _ (by omega), Nat.add_sub_cancel_left]
          simp [q_right, SimpleGraph.Walk.drop_getVert]
        rw [h0, h1, h2]
        refine ⟨fun hnc ↦ ?_, fun ⟨hin_l, _⟩ ↦ ?_⟩
        · by_cases hin_l : G.HasHead (w.getVert (i - 1)) (w.getVert i)
          · have hnon := (hw.2 (j - 1) (by omega)).1
            rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hnon
            exact hxeq ▸ hnon fun hc ↦ hnc ⟨hin_l, hxeq ▸ hc.2⟩
          · have hnon := (hw.2 (i - 1) (by omega)).1
            rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hnon
            exact hnon fun hc ↦ hin_l hc.1
        · rcases head_prop_ancestors (G.isAncestralSet_ancestors_union u v)
              (fun m hm ↦ (hw.2 m hm).2) (j - i) i j rfl hi_pos hij hjle hin_l with
            (htr | ⟨hrtg, hlast⟩) | hanc
          · exact (hG.1 (w.getVert i) (hxeq ▸ htr)).elim
          · rw [← hxeq] at hlast
            rcases reflTransGen_iff_eq_or_transGen.mp hrtg with heq_last | htr_last
            exacts [(hlast.ne heq_last).elim,
              (hG.not_mem_ancestors_of_hasHead hlast htr_last).elim]
          · exact hanc
      · let r := k - i
        have htake_len : (w.take i).length = i := by
          simp [Nat.min_eq_left (by omega : i ≤ w.length)]
        have h0 : w'.getVert k = w.getVert (j + r) := by
          rw [getVert_append_right' _ _ (by omega), htake_len]
          simp [q_right, SimpleGraph.Walk.drop_getVert, r]
        have h1 : w'.getVert (k + 1) = w.getVert (j + r + 1) := by
          rw [getVert_append_right' _ _ (by omega), htake_len,
            show k + 1 - i = r + 1 by omega]
          simp [q_right, SimpleGraph.Walk.drop_getVert, Nat.add_assoc]
        have h2 : w'.getVert (k + 2) = w.getVert (j + r + 2) := by
          rw [getVert_append_right' _ _ (by omega), htake_len,
            show k + 2 - i = r + 2 by omega]
          simp [q_right, SimpleGraph.Walk.drop_getVert, Nat.add_assoc]
        rw [h0, h1, h2]; exact hw.2 (j + r) (by omega)
    obtain ⟨p, hp, hp_start, hp_end⟩ :=
      ih w'.length (by omega) w' rfl hw'_ind
    refine ⟨p, hp, fun hh_start ↦ hp_start ?_, fun hh_end ↦ hp_end ?_⟩
    · rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
      · have hj_lt : j < w.length := by
          by_contra hge
          obtain rfl : j = w.length := by omega
          have huv : u = v := by
            have := hxeq; rw [w.getVert_zero, w.getVert_length] at this; exact this
          exact hne huv
        have hju : w.getVert j = u := by rw [← hxeq, w.getVert_zero]
        have hcol_j : G.HasHead (w.getVert (j - 1)) (w.getVert j) ∧
            G.HasHead (w.getVert (j + 1)) (w.getVert j) := by
          by_contra hnc
          have hm := (hw.2 (j - 1) (by omega)).1
          rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hm
          exact huM (hju ▸ hm hnc)
        have hv1 : w'.getVert 1 = w.getVert (j + 1) := by
          rw [getVert_append_right' _ _ (by simp), show (w.take 0).length = 0 by simp]
          simp [q_right, SimpleGraph.Walk.drop_getVert]
        let x := w.getVert (j + 1)
        have hcol_r : G.HasHead x (w.getVert j) := hcol_j.2
        rw [hju] at hcol_r
        rwa [hv1]
      · have hv1 : w'.getVert 1 = w.getVert 1 := by
          rw [getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : 1 ≤ i)]
        rwa [hv1]
    · rcases eq_or_lt_of_le hjle with rfl | hj_lt
      · have hi_pos : 0 < i := by
          by_contra h0; obtain rfl : i = 0 := by omega
          have huv : u = v := by
            have := hxeq; rw [w.getVert_zero, w.getVert_length] at this; exact this
          exact hne huv
        have hiv : w.getVert i = v := by rw [hxeq, w.getVert_length]
        have hcol_i : G.HasHead (w.getVert (i - 1)) (w.getVert i) ∧
            G.HasHead (w.getVert (i + 1)) (w.getVert i) := by
          by_contra hnc
          have hm := (hw.2 (i - 1) (by omega)).1
          rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hm
          exact hvM (hiv ▸ hm hnc)
        have hvend : w'.getVert (w'.length - 1) = w.getVert (i - 1) := by
          rw [hw'_len_eq, Nat.sub_self, Nat.add_zero,
            getVert_append_left' _ _ (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]),
            SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i - 1 ≤ i)]
        let x := w.getVert (i - 1)
        have hcol_l : G.HasHead x (w.getVert i) := hcol_i.1
        rw [hiv] at hcol_l
        rwa [hvend]
      · have hvend : w'.getVert (w'.length - 1) = w.getVert (w.length - 1) := by
          rw [hw'_len_eq, getVert_append_right' _ _
              (by simp [Nat.min_eq_left (by omega : i ≤ w.length)]; omega),
            show (w.take i).length = i by simp [Nat.min_eq_left (by omega : i ≤ w.length)]]
          simp only [q_right, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert]
          congr 1; omega
        rwa [hvend]

private lemma mem_ancestors_union_of_arrow_step {G : DirectedMixedGraph V} {M : Set V} {u v : V}
    {p : G.skeleton.Walk u v} (hp : G.IsInducingPathRel M p) :
    ∀ d : ℕ, ∀ s : ℕ, p.length - s = d → (hs : s < p.length) →
      G.arrow (p.getVert s) (p.getVert (s + 1)) →
      p.getVert s ∈ G.ancestors u ∪ G.ancestors v
  | 0, _, hd, hs, _ => by omega
  | d + 1, s, hd, hs, harr => by
    rcases eq_or_lt_of_le (by omega : s + 1 ≤ p.length) with heq | hlt
    · rw [heq, p.getVert_length] at harr
      exact .inr (.single harr)
    · by_cases hbwd : G.HasHead (p.getVert (s + 2)) (p.getVert (s + 1))
      · exact G.isAncestralSet_ancestors_union u v harr
          ((hp.2.2 s hlt).2 ⟨.inl harr, hbwd⟩)
      · have harr' : G.arrow (p.getVert (s + 1)) (p.getVert (s + 2)) :=
          arrow_of_skeleton_adj_of_not_hasHead (p.adj_getVert_succ hlt).symm hbwd
        exact G.isAncestralSet_ancestors_union u v harr
          (mem_ancestors_union_of_arrow_step hp d (s + 1) (by omega) hlt harr')

/-- On an ancestral graph `G`, if `p` is an inducing path relative to `M` from `u` to `v` and
`u ∉ G.ancestors v`, then the first edge of `p` has an arrowhead at `u`. -/
theorem IsAncestral.hasHead_start_of_isInducingPathRel {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {u v : V} {p : G.skeleton.Walk u v}
    (hp : G.IsInducingPathRel M p) (hnuv : u ∉ G.ancestors v) :
    G.HasHead (p.getVert 1) u := by
  by_contra hnh
  have hlen : 0 < p.length := hp.2.1
  have hadj0 : G.skeleton.Adj u (p.getVert 1) := by
    simpa using p.adj_getVert_succ hlen
  have harr0 : G.arrow u (p.getVert 1) := arrow_of_skeleton_adj_of_not_hasHead hadj0.symm hnh
  have hmem := mem_ancestors_union_of_arrow_step hp p.length 0 (Nat.sub_zero _) hp.2.1
    (by simpa using harr0)
  rw [p.getVert_zero] at hmem
  exact hmem.elim (hG.1 u) hnuv

/-- On an ancestral graph `G`, if `p` is an inducing path relative to `M` from `u` to `v` and
`v ∉ G.ancestors u`, then the final edge of `p` has an arrowhead at `v`. -/
theorem IsAncestral.hasHead_end_of_isInducingPathRel {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {u v : V} {p : G.skeleton.Walk u v}
    (hp : G.IsInducingPathRel M p) (hnvu : v ∉ G.ancestors u) :
    G.HasHead (p.getVert (p.length - 1)) v := by
  have hh := hG.hasHead_start_of_isInducingPathRel hp.reverse hnvu
  rwa [SimpleGraph.Walk.getVert_reverse] at hh

private lemma isInducingWalkRel_append {G : DirectedMixedGraph V} {M : Set V} {u x v : V}
    {p : G.skeleton.Walk u x} {q : G.skeleton.Walk x v}
    (hp_len : 1 ≤ p.length) (hq_len : 1 ≤ q.length)
    (hp_non : ∀ k : ℕ, k + 1 < p.length →
      ¬ (G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∈ M)
    (hp_col : ∀ k : ℕ, k + 1 < p.length →
      (G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
          G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1))) →
        p.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v)
    (hq_non : ∀ k : ℕ, k + 1 < q.length →
      ¬ (G.HasHead (q.getVert k) (q.getVert (k + 1)) ∧
          G.HasHead (q.getVert (k + 2)) (q.getVert (k + 1))) →
        q.getVert (k + 1) ∈ M)
    (hq_col : ∀ k : ℕ, k + 1 < q.length →
      (G.HasHead (q.getVert k) (q.getVert (k + 1)) ∧
          G.HasHead (q.getVert (k + 2)) (q.getVert (k + 1))) →
        q.getVert (k + 1) ∈ G.ancestors u ∪ G.ancestors v)
    (hx_head_l : G.HasHead (p.getVert (p.length - 1)) x)
    (hx_head_r : G.HasHead (q.getVert 1) x)
    (hx_anc : x ∈ G.ancestors u ∪ G.ancestors v) :
    G.IsInducingWalkRel M (p.append q) := by
  refine ⟨by rw [SimpleGraph.Walk.length_append]; omega, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · rw [getVert_append_left' p q (by omega), getVert_append_left' p q (by omega),
      getVert_append_left' p q (by omega)]
    exact ⟨hp_non k hlt, hp_col k hlt⟩
  · have h0 : (p.append q).getVert k = p.getVert (p.length - 1) := by
      rw [show k = p.length - 1 by omega, getVert_append_left' p q (by omega)]
    have h1 : (p.append q).getVert (k + 1) = x := by
      rw [heq, getVert_append_left' p q le_rfl, p.getVert_length]
    have h2 : (p.append q).getVert (k + 2) = q.getVert 1 := by
      rw [show k + 2 = p.length + 1 by omega, getVert_append_right' p q (by omega),
        Nat.add_sub_cancel_left]
    rw [h0, h1, h2]
    exact ⟨fun hnc ↦ (hnc ⟨hx_head_l, hx_head_r⟩).elim, fun _ ↦ hx_anc⟩
  · let r := k - p.length
    have h0 : (p.append q).getVert k = q.getVert r := getVert_append_right' p q (by omega)
    have h1 : (p.append q).getVert (k + 1) = q.getVert (r + 1) := by
      rw [getVert_append_right' p q (by omega)]; congr 1; omega
    have h2 : (p.append q).getVert (k + 2) = q.getVert (r + 2) := by
      rw [getVert_append_right' p q (by omega)]; congr 1; omega
    rw [h0, h1, h2]
    exact ⟨hq_non r (by omega), hq_col r (by omega)⟩

/-- Any walk in an ancestral graph `G` between distinct vertices `u ≠ v` outside `M` whose interior
vertices all lie in `M` and contain no colliders loop-erases to an inducing path relative to `M`
between `u` and `v`, preserving endpoint arrowheads. -/
theorem IsAncestral.exists_isInducingPathRel_of_interior_mem {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {u v : V} (hne : u ≠ v) (huM : u ∉ M) (hvM : v ∉ M)
    {w : G.skeleton.Walk u v} (hw_pos : 1 ≤ w.length)
    (hw_mem : ∀ k : ℕ, k + 1 < w.length → w.getVert (k + 1) ∈ M)
    (hw_nocol : ∀ k : ℕ, k + 1 < w.length →
      ¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1)))) :
    ∃ p : G.skeleton.Walk u v, G.IsInducingPathRel M p ∧
      (G.HasHead (w.getVert 1) u → G.HasHead (p.getVert 1) u) ∧
      (G.HasHead (w.getVert (w.length - 1)) v → G.HasHead (p.getVert (p.length - 1)) v) :=
  exists_isInducingPathRel_of_isInducingWalkRel hG hne huM hvM
    ⟨hw_pos, fun k hk ↦ ⟨fun _ ↦ hw_mem k hk, fun hc ↦ (hw_nocol k hk hc).elim⟩⟩

/-- Concatenating two inducing paths relative to `M` at a collider
`z ∈ G.ancestors u ∪ G.ancestors v` between distinct vertices `u ≠ v` outside `M` in an ancestral
graph `G` and loop-erasing yields an inducing path relative to `M` between `u` and `v`, preserving
endpoint arrowheads. -/
theorem IsAncestral.exists_isInducingPathRel_of_append {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {M : Set V} {u z v : V} (hne : u ≠ v) (huM : u ∉ M) (hvM : v ∉ M)
    {p : G.skeleton.Walk u z} {q : G.skeleton.Walk z v}
    (hp : G.IsInducingPathRel M p) (hq : G.IsInducingPathRel M q)
    (hz_anc : z ∈ G.ancestors u ∪ G.ancestors v)
    (hz_l : G.HasHead (p.getVert (p.length - 1)) z)
    (hz_r : G.HasHead (q.getVert 1) z) :
    ∃ r : G.skeleton.Walk u v, G.IsInducingPathRel M r ∧
      (G.HasHead (p.getVert 1) u → G.HasHead (r.getVert 1) u) ∧
      (G.HasHead (q.getVert (q.length - 1)) v → G.HasHead (r.getVert (r.length - 1)) v) := by
  have hsub_z : G.ancestors z ⊆ G.ancestors u ∪ G.ancestors v :=
    fun x hx ↦ hz_anc.elim (fun hu ↦ .inl (hx.trans hu)) (fun hv ↦ .inr (hx.trans hv))
  have hw : G.IsInducingWalkRel M (p.append q) :=
    isInducingWalkRel_append hp.2.1 hq.2.1
      (fun k hk ↦ (hp.isInducingWalkRel.2 k hk).1)
      (fun k hk hh ↦ ((hp.isInducingWalkRel.2 k hk).2 hh).elim .inl (fun h2 ↦ hsub_z h2))
      (fun k hk ↦ (hq.isInducingWalkRel.2 k hk).1)
      (fun k hk hh ↦ ((hq.isInducingWalkRel.2 k hk).2 hh).elim (fun h1 ↦ hsub_z h1) .inr)
      hz_l hz_r hz_anc
  obtain ⟨r, hr, hstart, hend⟩ :=
    exists_isInducingPathRel_of_isInducingWalkRel hG hne huM hvM hw
  refine ⟨r, hr, fun hh ↦ hstart ?_, fun hh ↦ hend ?_⟩
  · rwa [getVert_append_left' p q hp.2.1]
  · have hq_pos := hq.2.1
    rw [SimpleGraph.Walk.length_append, getVert_append_right' p q (by omega),
      show p.length + q.length - 1 - p.length = q.length - 1 by omega]
    exact hh

/-- **Maximality of marginalized ancestral graphs**: for any ancestral graph `G` and latent set
`M`, the marginalized graph `G.marginalize M` is maximal. -/
theorem IsAncestral.isMaximal_marginalize {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    (M : Set V) : (G.marginalize M).IsMaximal := by
  let H := G.marginalize M
  have hH : H.IsAncestral := hG.isAncestral_marginalize M
  rw [hH.isMaximal_iff_no_inducingPath]
  rintro u v hne hnadj ⟨c, hc⟩
  have hex_walk : ∀ d : ℕ, ∀ i : ℕ, c.length - i = d → (hi : i < c.length) →
      (i = 0 ∨ (c.getVert i).1 ∈ G.ancestors u.1 ∪ G.ancestors v.1) →
      ∃ w : G.skeleton.Walk (c.getVert i).1 v.1,
        1 ≤ w.length ∧
        (H.HasHead (c.getVert (i + 1)) (c.getVert i) → G.HasHead (w.getVert 1) (c.getVert i).1) ∧
        ∀ k : ℕ, k + 1 < w.length →
          (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
              G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
            w.getVert (k + 1) ∈ M) ∧
          ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
              G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
            w.getVert (k + 1) ∈ G.ancestors u.1 ∪ G.ancestors v.1) := by
    intro d; induction d with
    | zero => intro i hd hi; omega
    | succ d ih =>
      intro i hd hi hi_anc
      have hadj_step : H.skeleton.Adj (c.getVert i) (c.getVert (i + 1)) := c.adj_getVert_succ hi
      obtain ⟨_, p, hp⟩ := (hG.marginalize_skeleton_adj M _ _).mp hadj_step
      have hsub_left : G.ancestors (c.getVert i).1 ⊆ G.ancestors u.1 ∪ G.ancestors v.1 := by
        rcases hi_anc with rfl | hmem
        · rw [c.getVert_zero]; exact Set.subset_union_left
        · intro z hz; exact hmem.elim (fun hu ↦ .inl (hz.trans hu)) (fun hv ↦ .inr (hz.trans hv))
      have hstart : H.HasHead (c.getVert (i + 1)) (c.getVert i) →
          G.HasHead (p.getVert 1) (c.getVert i).1 := fun hh ↦
        hG.hasHead_start_of_isInducingPathRel hp ((marginalize_hasHead_iff G M _ _).mp hh).2.2
      rcases eq_or_lt_of_le (by omega : i + 1 ≤ c.length) with heq | hlt
      · have hvend : c.getVert (i + 1) = v := by rw [heq, c.getVert_length]
        let p' : G.skeleton.Walk (c.getVert i).1 v.1 := p.copy rfl (congrArg Subtype.val hvend)
        refine ⟨p', by simpa [p'] using hp.2.1, fun hh ↦ by simpa [p'] using hstart hh,
          fun k hk ↦ ?_⟩
        have hk' : k + 1 < p.length := by simpa [p'] using hk
        have hw_step := hp.isInducingWalkRel.2 k hk'
        simp only [p', SimpleGraph.Walk.getVert_copy]
        refine ⟨hw_step.1, fun hh ↦ ?_⟩
        rcases hw_step.2 hh with h1 | h2
        · exact hsub_left h1
        · let x := p.getVert (k + 1)
          have h2' : x ∈ G.ancestors (c.getVert (i + 1)).1 := h2
          rw [hvend] at h2'
          exact .inr h2'
      · obtain ⟨hh_l, hh_r, hanc_mid⟩ := hc.2.2 i hlt
        have hmid_uv : (c.getVert (i + 1)).1 ∈ G.ancestors u.1 ∪ G.ancestors v.1 := by
          rcases hanc_mid with hu | hv
          exacts [.inl ((hG.ancestors_marginalize_iff M _ _).mp hu),
            .inr ((hG.ancestors_marginalize_iff M _ _).mp hv)]
        have hsub_mid : G.ancestors (c.getVert (i + 1)).1 ⊆ G.ancestors u.1 ∪ G.ancestors v.1 :=
          fun z hz ↦ hmid_uv.elim (fun hu ↦ .inl (hz.trans hu)) (fun hv ↦ .inr (hz.trans hv))
        obtain ⟨q, hq_len, hq_start, hq_int⟩ := ih (i + 1) (by omega) hlt (.inr hmid_uv)
        have hend_p : G.HasHead (p.getVert (p.length - 1)) (c.getVert (i + 1)).1 :=
          hG.hasHead_end_of_isInducingPathRel hp ((marginalize_hasHead_iff G M _ _).mp hh_l).2.2
        have hstart_q : G.HasHead (q.getVert 1) (c.getVert (i + 1)).1 := hq_start hh_r
        have hpos_pq : 1 ≤ (p.append q).length := by
          rw [SimpleGraph.Walk.length_append]; have := hp.2.1; omega
        refine ⟨p.append q, hpos_pq, fun hh ↦ ?_, fun k hk ↦ ?_⟩
        · rw [getVert_append_left' p q hp.2.1]; exact hstart hh
        · rcases lt_trichotomy (k + 1) p.length with hlt' | heq' | hgt'
          · rw [getVert_append_left' p q (by omega), getVert_append_left' p q (by omega),
              getVert_append_left' p q (by omega)]
            exact ⟨(hp.isInducingWalkRel.2 k hlt').1,
              fun hh ↦ ((hp.isInducingWalkRel.2 k hlt').2 hh).elim
                (fun h1 ↦ hsub_left h1) (fun h2 ↦ hsub_mid h2)⟩
          · have h0 : (p.append q).getVert k = p.getVert (p.length - 1) := by
              rw [show k = p.length - 1 by omega, getVert_append_left' p q (by omega)]
            have h1 : (p.append q).getVert (k + 1) = (c.getVert (i + 1)).1 := by
              rw [heq', getVert_append_left' p q le_rfl, p.getVert_length]
            have h2 : (p.append q).getVert (k + 2) = q.getVert 1 := by
              rw [show k + 2 = p.length + 1 by omega, getVert_append_right' p q (by omega),
                Nat.add_sub_cancel_left]
            rw [h0, h1, h2]
            exact ⟨fun hnc ↦ (hnc ⟨hend_p, hstart_q⟩).elim, fun _ ↦ hmid_uv⟩
          · let r := k - p.length
            rw [getVert_append_right' p q (by omega),
              show (p.append q).getVert (k + 1) = q.getVert (r + 1) by
                rw [getVert_append_right' p q (by omega)]; congr 1; omega,
              show (p.append q).getVert (k + 2) = q.getVert (r + 2) by
                rw [getVert_append_right' p q (by omega)]; congr 1; omega]
            rw [SimpleGraph.Walk.length_append] at hk
            exact hq_int r (by omega)
  obtain ⟨w, hw_len, -, hw_int⟩ := hex_walk c.length 0 (Nat.sub_zero _) hc.2.1 (.inl rfl)
  let w_uv : G.skeleton.Walk u.1 v.1 := w.copy (congrArg Subtype.val c.getVert_zero) rfl
  have hw_ind : G.IsInducingWalkRel M w_uv := by
    refine ⟨by simpa [w_uv] using hw_len, fun k hk ↦ ?_⟩
    simp only [w_uv, SimpleGraph.Walk.getVert_copy]
    exact hw_int k (by simpa [w_uv] using hk)
  obtain ⟨p, hp, -, -⟩ := exists_isInducingPathRel_of_isInducingWalkRel hG
    (Subtype.val_injective.ne hne) u.2 v.2 hw_ind
  exact hnadj ((hG.marginalize_skeleton_adj M u v).mpr ⟨hne, p, hp⟩)

end MarginalizeSeparation

end DirectedMixedGraph

end ProbabilityTheory
