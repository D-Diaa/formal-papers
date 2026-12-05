module

public import PaperLib.Combinatorics.GraphConvexity.Accessibility
public import PaperLib.Combinatorics.ImpartialGame.Grundy

import Batteries.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.UpperLower.Basic
import Mathlib.Tactic.FinCases

/-!
# Impartial Avoidance Games on Convex Geometries and the Avoidance Nim-Spectrum

This module develops impartial avoidance games on abstract convexity spaces and convex geometries,
following Ernst–Sieben (2018), McCoy–Sieben (2021), and Shim (2025, Section 6). Given
`C : Set (Set α)` and `W : Set α`, players start from `∅` and alternately insert `x ∉ P` keeping
`¬ W ⊆ convexityHull C (insert x P)`; the first unable to move loses. We define
`Set.avoidanceDigraph` and `Set.avoidanceNim`, prove hull invariance, equivalence transport,
disjunctive-sum compatibility (`Digraph.cartSum`), and the XOR-`1` free-point augmentation law
(`Set.avoidanceNim_optionFamily`), formalize `Set.AvoidanceNimSpectrumConjecture` with universe
transfer to `Type 0`, and realize every `k ≤ 5` via finite poset downsets.
-/

public section

namespace Set

/-! ### Avoidance Game Digraph and Nim-Number -/

section AvoidanceGame

variable {α : Type*}

/-- The impartial avoidance game digraph `Set.avoidanceDigraph C W` on `Set α`. -/
def avoidanceDigraph (C : Set (Set α)) (W : Set α) : Digraph (Set α) where
  Adj P Q :=
    ¬ W ⊆ convexityHull C P ∧ ¬ W ⊆ convexityHull C Q ∧ ∃ x : α, x ∉ P ∧ Q = insert x P

/-- Definitional equality for `Set.avoidanceDigraph`. -/
theorem avoidanceDigraph_def (C : Set (Set α)) (W : Set α) :
    avoidanceDigraph C W = ⟨fun P Q ↦ ¬ W ⊆ convexityHull C P ∧
      ¬ W ⊆ convexityHull C Q ∧ ∃ x : α, x ∉ P ∧ Q = insert x P⟩ := by rfl

/-- Adjacency characterization for `Set.avoidanceDigraph`. -/
@[simp, grind =]
theorem avoidanceDigraph_adj {C : Set (Set α)} {W P Q : Set α} :
    (avoidanceDigraph C W).Adj P Q ↔ ¬ W ⊆ convexityHull C P ∧
      ¬ W ⊆ convexityHull C Q ∧ ∃ x : α, x ∉ P ∧ Q = insert x P := by rfl

/-- Constructor for legal moves `P → insert x P` in `Set.avoidanceDigraph`. -/
theorem avoidanceDigraph_adj_of_insert {C : Set (Set α)} {W P : Set α} {x : α}
    (hP : ¬ W ⊆ convexityHull C P) (hQ : ¬ W ⊆ convexityHull C (insert x P)) (hx : x ∉ P) :
    (avoidanceDigraph C W).Adj P (insert x P) := ⟨hP, hQ, x, hx, rfl⟩

/-- Every legal move in `Set.avoidanceDigraph` strictly enlarges the played set. -/
theorem avoidanceDigraph_ssubset_of_adj {C : Set (Set α)} {W P Q : Set α}
    (h : (avoidanceDigraph C W).Adj P Q) : P ⊂ Q := by
  rcases h with ⟨_, _, x, hx, rfl⟩; exact ssubset_insert hx

/-- Any position whose convex hull already contains `W` is a sink in `Set.avoidanceDigraph`. -/
theorem avoidanceDigraph_isSink_of_subset {C : Set (Set α)} {W P : Set α}
    (hW : W ⊆ convexityHull C P) : (avoidanceDigraph C W).IsSink P :=
  fun _ h ↦ (avoidanceDigraph_adj.mp h).1 hW

/-- When `α` is finite, reverse adjacency in `Set.avoidanceDigraph` is well-founded. -/
theorem wellFounded_flip_avoidanceDigraph [Finite α] (C : Set (Set α)) (W : Set α) :
    WellFounded (flip (avoidanceDigraph C W).Adj) := by
  classical
  refine Digraph.wellFounded_flip_of_measure
    (f := fun P : Set α ↦ (Set.univ \ P).toFinite.toFinset.card) fun {P Q} hPQ ↦ ?_
  rcases avoidanceDigraph_adj.mp hPQ with ⟨_, _, x, hx, rfl⟩
  rw [show (Set.univ \ insert x P).toFinite.toFinset = (Set.univ \ P).toFinite.toFinset.erase x
    from by ext y; simp [eq_comm]]
  exact Finset.card_erase_lt_of_mem (by simp [hx])

/-- When `α` is finite, `Set.avoidanceDigraph C W` is out-locally finite. -/
theorem isOutLocallyFinite_avoidanceDigraph [Finite α] (C : Set (Set α)) (W : Set α) :
    (avoidanceDigraph C W).IsOutLocallyFinite :=
  Digraph.IsOutLocallyFinite.of_finite (avoidanceDigraph C W)

/-- The Sprague–Grundy Nim-number `Set.avoidanceNim C W` starting from `∅`. -/
noncomputable def avoidanceNim [Finite α] (C : Set (Set α)) (W : Set α) : ℕ :=
  (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
    (isOutLocallyFinite_avoidanceDigraph C W) ∅

/-- Definitional equality for `Set.avoidanceNim`. -/
theorem avoidanceNim_def [Finite α] (C : Set (Set α)) (W : Set α) :
    avoidanceNim C W = (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
      (isOutLocallyFinite_avoidanceDigraph C W) ∅ := by rfl

/-- Witness-independent equality relating `Set.avoidanceNim` to `Digraph.grundy` at `∅`. -/
theorem avoidanceNim_eq_grundy [Finite α] (C : Set (Set α)) (W : Set α)
    {hwf : WellFounded (flip (avoidanceDigraph C W).Adj)}
    {hfin : (avoidanceDigraph C W).IsOutLocallyFinite} :
    avoidanceNim C W = (avoidanceDigraph C W).grundy hwf hfin ∅ := by rw [avoidanceNim_def]

/-- If `W ⊆ convexityHull C ∅`, then `∅` is terminal and `Set.avoidanceNim C W = 0`. -/
theorem avoidanceNim_eq_zero_of_subset [Finite α] {C : Set (Set α)} {W : Set α}
    (hW : W ⊆ convexityHull C ∅) : avoidanceNim C W = 0 :=
  avoidanceNim_def C W ▸ Digraph.grundy_eq_zero_of_isSink (avoidanceDigraph_isSink_of_subset hW)

/-- Two avoidance games with equivalent hull-containment predicates have identical digraphs. -/
theorem avoidanceDigraph_eq_of_hull_subset_iff {C₁ C₂ : Set (Set α)} {W₁ W₂ : Set α}
    (h : ∀ P : Set α, W₁ ⊆ convexityHull C₁ P ↔ W₂ ⊆ convexityHull C₂ P) :
    avoidanceDigraph C₁ W₁ = avoidanceDigraph C₂ W₂ := by
  ext P Q; simp only [avoidanceDigraph_adj, h P, h Q]

/-- Two avoidance games with equivalent hull-containment predicates have equal Nim-numbers. -/
theorem avoidanceNim_eq_of_hull_subset_iff [Finite α] {C₁ C₂ : Set (Set α)} {W₁ W₂ : Set α}
    (h : ∀ P : Set α, W₁ ⊆ convexityHull C₁ P ↔ W₂ ⊆ convexityHull C₂ P) :
    avoidanceNim C₁ W₁ = avoidanceNim C₂ W₂ := by
  simp only [avoidanceNim_def, avoidanceDigraph_eq_of_hull_subset_iff h]

/-- In a convexity family `C`, target sets with equal convex hulls have equal Nim-numbers. -/
theorem avoidanceNim_eq_of_convexityHull_eq [Finite α] {C : Set (Set α)}
    (hC : IsConvexityFamily C) {W₁ W₂ : Set α}
    (hW : convexityHull C W₁ = convexityHull C W₂) : avoidanceNim C W₁ = avoidanceNim C W₂ :=
  avoidanceNim_eq_of_hull_subset_iff fun P ↦ let hP := convexityHull_mem hC P
    ⟨fun h1 ↦ (subset_convexityHull C W₂).trans (hW ▸ convexityHull_min h1 hP),
     fun h2 ↦ (subset_convexityHull C W₁).trans (hW.symm ▸ convexityHull_min h2 hP)⟩

/-- Replacing `W` by `convexityHull C W` in a convexity family preserves `Set.avoidanceNim`. -/
theorem avoidanceNim_convexityHull [Finite α] {C : Set (Set α)}
    (hC : IsConvexityFamily C) (W : Set α) :
    avoidanceNim C (convexityHull C W) = avoidanceNim C W :=
  avoidanceNim_eq_of_convexityHull_eq hC (convexityHull_idem hC W)

end AvoidanceGame

/-! ### Transport, Disjunctive Sums, and Free-Point Augmentation -/

section TransportAndSum

variable {α : Type*} {β : Type*}

/-- Transporting `C` and `P` along an equivalence commutes with `convexityHull`. -/
theorem convexityHull_image_equiv (C : Set (Set α)) (P : Set α) (e : α ≃ β) :
    convexityHull (Set.image e '' C) (e '' P) = e '' convexityHull C P := by
  ext y; rw [mem_convexityHull_iff]
  refine ⟨fun hy ↦ ⟨e.symm y, mem_convexityHull_iff.mpr fun T hTC hPT ↦ ?_,
      e.apply_symm_apply y⟩, ?_⟩
  · rcases hy ⟨T, hTC, rfl⟩ (image_mono hPT) with ⟨x, hxT, hxy⟩
    exact (e.eq_symm_apply.mpr hxy) ▸ hxT
  · rintro ⟨x, hx, rfl⟩ _ ⟨T, hTC, rfl⟩ hePT
    exact ⟨x, (mem_convexityHull_iff.mp hx) hTC
      ((Set.image_subset_image_iff e.injective).mp hePT), rfl⟩

/-- Transport along an equivalence preserves `Set.IsConvexityFamily`. -/
theorem IsConvexityFamily.image_equiv {C : Set (Set α)} (hC : IsConvexityFamily C)
    (e : α ≃ β) : IsConvexityFamily (Set.image e '' C) := by
  refine ⟨⟨∅, hC.empty_mem, image_empty e⟩,
    ⟨Set.univ, hC.univ_mem, by simp [Set.image_univ, e.surjective.range_eq]⟩, ?_, ?_⟩
  · rintro D ⟨T, hTD⟩ hDC; rcases hDC hTD with ⟨S₀, hS₀, rfl⟩
    refine ⟨⋂₀ {S ∈ C | e '' S ∈ D}, hC.sInter_nonempty_mem ⟨S₀, hS₀, hTD⟩ fun _ h ↦ h.1, ?_⟩
    ext y; simp only [mem_image, mem_sInter, mem_ofPred_eq]
    refine ⟨fun ⟨x, hx, hxy⟩ U hU ↦ ?_,
      fun hy ↦ ⟨e.symm y, fun S ⟨_, hSD⟩ ↦ ?_, e.apply_symm_apply y⟩⟩
    · rcases hDC hU with ⟨S, hSC, rfl⟩; exact ⟨x, hx S ⟨hSC, hU⟩, hxy⟩
    · rcases hy (e '' S) hSD with ⟨x, hxS, hxy⟩; exact (e.eq_symm_apply.mpr hxy) ▸ hxS
  · rintro D ⟨T, hTD⟩ hDC hchain; rcases hDC hTD with ⟨S₀, hS₀, rfl⟩
    have hch : IsChain (· ⊆ ·) {S ∈ C | e '' S ∈ D} := fun S₁ h₁ S₂ h₂ hne ↦
      (hchain h₁.2 h₂.2 fun h ↦ hne (e.injective.image_injective h)).imp
        (Set.image_subset_image_iff e.injective).mp (Set.image_subset_image_iff e.injective).mp
    refine ⟨⋃₀ {S ∈ C | e '' S ∈ D},
      hC.sUnion_chain_mem ⟨S₀, hS₀, hTD⟩ (fun _ h ↦ h.1) hch, ?_⟩
    ext y; simp only [mem_image, mem_sUnion, mem_ofPred_eq]
    refine ⟨fun ⟨x, ⟨S, ⟨_, hSD⟩, hxS⟩, hxy⟩ ↦ ⟨e '' S, hSD, x, hxS, hxy⟩, fun ⟨U, hU, hyU⟩ ↦ ?_⟩
    rcases hDC hU with ⟨S, hSC, rfl⟩; rcases hyU with ⟨x, hxS, rfl⟩
    exact ⟨x, ⟨S, ⟨hSC, hU⟩, hxS⟩, rfl⟩

/-- Transport along an equivalence preserves `Set.IsConvexGeometryFamily`. -/
theorem IsConvexGeometryFamily.image_equiv {C : Set (Set α)} (hCG : IsConvexGeometryFamily C)
    (e : α ≃ β) : IsConvexGeometryFamily (Set.image e '' C) := by
  refine ⟨hCG.isConvexityFamily.image_equiv e, ?_⟩; rintro _ ⟨S, hSC, rfl⟩
  have hExt : convexityExt (Set.image e '' C) (e '' S) = e '' convexityExt C S := by
    ext y; simp only [mem_convexityExt_iff, mem_image]
    refine ⟨fun ⟨⟨x, hxS, hxy⟩, T, hTC, hTeq⟩ ↦ ⟨x, ⟨hxS, ?_⟩, hxy⟩,
      fun ⟨x, ⟨hxS, hxExt⟩, hxy⟩ ↦ ⟨⟨x, hxS, hxy⟩, S \ {x}, hxExt,
        by rw [← hxy, Set.image_sdiff e.injective, image_singleton]⟩⟩
    have hsub : e '' (S \ {x}) = e '' T := by
      rw [Set.image_sdiff e.injective, image_singleton, hxy, hTeq]
    exact (e.injective.image_injective hsub) ▸ hTC
  rw [hExt, convexityHull_image_equiv, hCG.convexityHull_convexityExt hSC]

/-- An equivalence `e : α ≃ β` induces a digraph isomorphism between avoidance game digraphs. -/
def avoidanceDigraphIso (C : Set (Set α)) (W : Set α) (e : α ≃ β) :
    (avoidanceDigraph C W).Iso (avoidanceDigraph (Set.image e '' C) (e '' W)) where
  toFun P := e '' P; invFun Q := e.symm '' Q
  left_inv P := by ext x; simp
  right_inv Q := by ext y; simp
  map_rel_iff' {P Q} := by
    simp only [Equiv.coe_fn_mk, avoidanceDigraph_adj, convexityHull_image_equiv,
      Set.image_subset_image_iff e.injective]
    refine ⟨fun ⟨hP, hQ, y, hy, hPQ⟩ ↦ ⟨hP, hQ, e.symm y,
        fun hxP ↦ hy ⟨e.symm y, hxP, e.apply_symm_apply y⟩, ?_⟩,
      fun ⟨hP, hQ, x, hx, hPQ⟩ ↦ ⟨hP, hQ, e x,
        fun ⟨z, hzP, hzx⟩ ↦ hx (e.injective hzx ▸ hzP), hPQ ▸ Set.image_insert_eq⟩⟩
    apply e.injective.image_injective; rw [hPQ, Set.image_insert_eq, e.apply_symm_apply]

/-- Application formula for `Set.avoidanceDigraphIso`. -/
@[simp]
theorem avoidanceDigraphIso_apply (C : Set (Set α)) (W : Set α) (e : α ≃ β) (P : Set α) :
    avoidanceDigraphIso C W e P = e '' P := by rfl

/-- `Set.avoidanceNim` is invariant under ground-set equivalences. -/
theorem avoidanceNim_congr_of_equiv [Finite α] [Finite β] (C : Set (Set α)) (W : Set α)
    (e : α ≃ β) : avoidanceNim (Set.image e '' C) (e '' W) = avoidanceNim C W := by
  rw [avoidanceNim_def, avoidanceNim_def]
  simpa only [avoidanceDigraphIso_apply, image_empty] using
    (avoidanceDigraphIso C W e).grundy_eq _ _ _ _ ∅

/-- Bouton's XOR formula for the disjunctive sum of two avoidance games at `(P, Q)`. -/
theorem avoidanceDigraph_grundy_cartSum [Finite α] [Finite β]
    (C₁ : Set (Set α)) (W₁ : Set α) (C₂ : Set (Set β)) (W₂ : Set β) (P : Set α) (Q : Set β) :
    ((avoidanceDigraph C₁ W₁).cartSum (avoidanceDigraph C₂ W₂)).grundy
        (Digraph.cartSum_wellFounded_flip (wellFounded_flip_avoidanceDigraph C₁ W₁)
          (wellFounded_flip_avoidanceDigraph C₂ W₂))
        ((isOutLocallyFinite_avoidanceDigraph C₁ W₁).cartSum
          (isOutLocallyFinite_avoidanceDigraph C₂ W₂)) (P, Q) =
      (avoidanceDigraph C₁ W₁).grundy (wellFounded_flip_avoidanceDigraph C₁ W₁)
          (isOutLocallyFinite_avoidanceDigraph C₁ W₁) P ^^^
        (avoidanceDigraph C₂ W₂).grundy (wellFounded_flip_avoidanceDigraph C₂ W₂)
          (isOutLocallyFinite_avoidanceDigraph C₂ W₂) Q :=
  Digraph.grundy_cartSum P Q

/-- Bouton's XOR formula for the disjunctive sum of two avoidance games from `(∅, ∅)`. -/
theorem avoidanceNim_cartSum [Finite α] [Finite β]
    (C₁ : Set (Set α)) (W₁ : Set α) (C₂ : Set (Set β)) (W₂ : Set β) :
    ((avoidanceDigraph C₁ W₁).cartSum (avoidanceDigraph C₂ W₂)).grundy
        (Digraph.cartSum_wellFounded_flip (wellFounded_flip_avoidanceDigraph C₁ W₁)
          (wellFounded_flip_avoidanceDigraph C₂ W₂))
        ((isOutLocallyFinite_avoidanceDigraph C₁ W₁).cartSum
          (isOutLocallyFinite_avoidanceDigraph C₂ W₂)) (∅, ∅) =
      avoidanceNim C₁ W₁ ^^^ avoidanceNim C₂ W₂ :=
  avoidanceDigraph_grundy_cartSum C₁ W₁ C₂ W₂ ∅ ∅

/-- Sprague–Grundy Conway pre-game equivalence for the avoidance game starting at `∅`. -/
theorem avoidanceDigraph_toPGame_equiv_nim {α : Type*} [Finite α]
    (C : Set (Set α)) (W : Set α) :
    ((avoidanceDigraph C W).toPGame (wellFounded_flip_avoidanceDigraph C W) ∅).Equiv
      (SetTheory.PGame.nim (avoidanceNim C W : Ordinal)) :=
  Digraph.toPGame_equiv_nim_grundy (wellFounded_flip_avoidanceDigraph C W)
    (isOutLocallyFinite_avoidanceDigraph C W) ∅

/-- Free-point augmentation `Set.optionFamily C` on `Option α`. -/
def optionFamily (C : Set (Set α)) : Set (Set (Option α)) :=
  {S : Set (Option α) | Option.some ⁻¹' S ∈ C}

/-- Definitional equality for `Set.optionFamily`. -/
theorem optionFamily_def (C : Set (Set α)) :
    optionFamily C = {S : Set (Option α) | Option.some ⁻¹' S ∈ C} := by rfl

/-- Membership characterization for `Set.optionFamily`. -/
@[simp, grind =]
theorem mem_optionFamily_iff {C : Set (Set α)} {S : Set (Option α)} :
    S ∈ optionFamily C ↔ Option.some ⁻¹' S ∈ C := by rfl

/-- Taking `Option.some`-preimages commutes with `convexityHull (optionFamily C)`. -/
theorem preimage_some_convexityHull_optionFamily (C : Set (Set α)) (Q : Set (Option α)) :
    Option.some ⁻¹' convexityHull (optionFamily C) Q = convexityHull C (Option.some ⁻¹' Q) := by
  ext x; rw [mem_preimage, mem_convexityHull_iff, mem_convexityHull_iff]
  refine ⟨fun hx T hTC hQT ↦ ?_, fun hx T' hT'C hQT' ↦ hx hT'C fun _ hz ↦ hQT' hz⟩
  have hmem : insert none (Option.some '' T) ∈ optionFamily C := by
    rw [mem_optionFamily_iff]; convert hTC using 1; ext y; simp
  have hsub : Q ⊆ insert none (Option.some '' T) := fun z hz ↦ by
    cases z with
    | none => exact mem_insert none _
    | some a => exact mem_insert_of_mem none ⟨a, hQT hz, rfl⟩
  obtain ⟨a, haT, hax⟩ := (mem_insert_iff.mp (hx hmem hsub)).resolve_left (by simp)
  exact Option.some.inj hax ▸ haT

/-- Free-point augmentation preserves `Set.IsConvexityFamily`. -/
theorem IsConvexityFamily.optionFamily {C : Set (Set α)} (hC : IsConvexityFamily C) :
    IsConvexityFamily (Set.optionFamily C) := by
  refine ⟨by simpa [mem_optionFamily_iff] using hC.empty_mem,
    by simpa [mem_optionFamily_iff] using hC.univ_mem, ?_, ?_⟩
  · intro D hDne hDC; rw [mem_optionFamily_iff, preimage_sInter, ← sInter_image]
    exact hC.sInter_nonempty_mem (hDne.image _) fun _ ⟨S, hSD, h⟩ ↦ h ▸ hDC hSD
  · intro D hDne hDC hch; rw [mem_optionFamily_iff, preimage_sUnion, ← sUnion_image]
    refine hC.sUnion_chain_mem (hDne.image _) (fun _ ⟨S, hSD, h⟩ ↦ h ▸ hDC hSD) ?_
    rintro _ ⟨S₁, hS₁, rfl⟩ _ ⟨S₂, hS₂, rfl⟩ hne
    exact (hch hS₁ hS₂ fun h ↦ hne (congrArg (Option.some ⁻¹' ·) h)).imp
      preimage_mono preimage_mono

/-- Free-point augmentation preserves `Set.IsConvexGeometryFamily`. -/
theorem IsConvexGeometryFamily.optionFamily {C : Set (Set α)}
    (hCG : IsConvexGeometryFamily C) : IsConvexGeometryFamily (Set.optionFamily C) := by
  refine ⟨hCG.isConvexityFamily.optionFamily, fun S hS ↦ ?_⟩
  have hpreExt : Option.some ⁻¹' convexityExt (Set.optionFamily C) S =
      convexityExt C (Option.some ⁻¹' S) := by
    ext x; simp only [mem_preimage, mem_convexityExt_iff, mem_optionFamily_iff]
    rw [show Option.some ⁻¹' (S \ {Option.some x}) = (Option.some ⁻¹' S) \ {x}
      from by ext y; simp]
  refine subset_antisymm (convexityHull_min (convexityExt_subset _ S) hS) fun y hy ↦ ?_
  cases y with
  | none => exact subset_convexityHull (Set.optionFamily C) _ ⟨hy, by
      rw [mem_optionFamily_iff, show Option.some ⁻¹' (S \ {none}) = Option.some ⁻¹' S
        from by ext x; simp]; exact hS⟩
  | some x =>
    have hx : x ∈ Option.some ⁻¹' S := hy
    rwa [← hCG.convexityHull_convexityExt hS, ← hpreExt,
      ← preimage_some_convexityHull_optionFamily] at hx

private lemma optionFamily_grundy_aux [Finite α] (C : Set (Set α)) (W : Set α) :
    ∀ R : Set (Option α), ¬ W ⊆ convexityHull C (Option.some ⁻¹' R) →
      (none ∈ R → (avoidanceDigraph (optionFamily C) (Option.some '' W)).grundy
        (wellFounded_flip_avoidanceDigraph _ _) (isOutLocallyFinite_avoidanceDigraph _ _) R =
        (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
          (isOutLocallyFinite_avoidanceDigraph C W) (Option.some ⁻¹' R)) ∧
      (none ∉ R → (avoidanceDigraph (optionFamily C) (Option.some '' W)).grundy
        (wellFounded_flip_avoidanceDigraph _ _) (isOutLocallyFinite_avoidanceDigraph _ _) R =
        (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
          (isOutLocallyFinite_avoidanceDigraph C W) (Option.some ⁻¹' R) ^^^ 1) := by
  classical
  set G' := avoidanceDigraph (optionFamily C) (Option.some '' W); set G := avoidanceDigraph C W
  set hwf' := wellFounded_flip_avoidanceDigraph (optionFamily C) (Option.some '' W)
  set hfin' := isOutLocallyFinite_avoidanceDigraph (optionFamily C) (Option.some '' W)
  set hwf := wellFounded_flip_avoidanceDigraph C W
  set hfin := isOutLocallyFinite_avoidanceDigraph C W
  have havoid (Q : Set (Option α)) : (Option.some '' W ⊆ convexityHull (optionFamily C) Q) ↔
      W ⊆ convexityHull C (Option.some ⁻¹' Q) :=
    ⟨fun h x hx ↦ by simpa [← preimage_some_convexityHull_optionFamily] using h ⟨x, hx, rfl⟩,
      fun h _ ⟨x, hx, hE⟩ ↦ hE ▸ by simpa [← preimage_some_convexityHull_optionFamily] using h hx⟩
  have hpreN (R : Set (Option α)) : Option.some ⁻¹' insert (none : Option α) R =
      Option.some ⁻¹' R := by ext x; simp
  have hpreS (R : Set (Option α)) (x : α) : Option.some ⁻¹' insert (Option.some x) R =
      insert x (Option.some ⁻¹' R) := by ext z; simp
  intro R; induction R using hwf'.induction with | h R ih =>
    intro hR
    have hstep (b : ℕ) (hb : (none ∈ R → b = 0) ∧ (none ∉ R → b = 1)) :
        G'.grundy hwf' hfin' R = G.grundy hwf hfin (Option.some ⁻¹' R) ^^^ b := by
      refine Digraph.grundy_eq_iff.mpr ⟨?_, ?_⟩
      · intro R' hRR'; rcases avoidanceDigraph_adj.mp hRR' with ⟨_, hR'W, y, hyR, rfl⟩
        have hR'sub := (havoid _).not.mp hR'W; have ih' := ih (insert y R) hRR' hR'sub
        cases y with
        | none =>
          rw [ih'.1 (mem_insert none R), hpreN, hb.2 hyR]; intro hxor
          have h1 := congrArg (G.grundy hwf hfin (Option.some ⁻¹' R) ^^^ ·) hxor
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1; exact absurd h1 (by decide)
        | some x =>
          have hne := Digraph.grundy_ne_of_adj (hwf := hwf) (hfin := hfin)
            (avoidanceDigraph_adj_of_insert hR (hpreS R x ▸ hR'sub) hyR)
          by_cases hn : none ∈ R
          · rw [ih'.1 (mem_insert_of_mem _ hn), hpreS, hb.1 hn, Nat.xor_zero]; exact hne
          · rw [ih'.2 (by simp [hn]), hpreS, hb.2 hn]; intro hxor
            have h1 := congrArg (· ^^^ 1) hxor
            rw [Nat.xor_xor_cancel_right, Nat.xor_xor_cancel_right] at h1; exact hne h1
      · intro k hk
        have hlift (k' : ℕ) (hk' : k' < G.grundy hwf hfin (Option.some ⁻¹' R)) :
            ∃ P' : Set (Option α), G'.Adj R P' ∧ G.grundy hwf hfin (Option.some ⁻¹' P') = k' ∧
              (none ∈ P' ↔ none ∈ R) ∧ ¬ W ⊆ convexityHull C (Option.some ⁻¹' P') := by
          obtain ⟨P', hPP', hP'k⟩ :=
            Digraph.exists_adj_grundy_eq (hwf := hwf) (hfin := hfin) hk'
          rcases avoidanceDigraph_adj.mp hPP' with ⟨_, hP'W, x, hx, rfl⟩
          exact ⟨insert (Option.some x) R, avoidanceDigraph_adj_of_insert ((havoid R).not.mpr hR)
            ((havoid _).not.mpr (hpreS R x ▸ hP'W)) hx,
            by rw [hpreS, hP'k], by simp, hpreS R x ▸ hP'W⟩
        by_cases hn : none ∈ R
        · rw [hb.1 hn, Nat.xor_zero] at hk; obtain ⟨Q', hQ', hQk, hnone', hQ'sub⟩ := hlift k hk
          exact ⟨Q', hQ', by rw [(ih Q' hQ' hQ'sub).1 (hnone'.mpr hn), hQk]⟩
        · rw [hb.2 hn] at hk; rcases Nat.lt_xor_cases hk with hkG | hkb
          · obtain ⟨Q', hQ', hQk, hnone', hQ'sub⟩ := hlift (k ^^^ 1) hkG
            exact ⟨Q', hQ', by rw [(ih Q' hQ' hQ'sub).2 (fun h ↦ hn (hnone'.mp h)),
              hQk, Nat.xor_xor_cancel_right]⟩
          · have h0 : k ^^^ G.grundy hwf hfin (Option.some ⁻¹' R) = 0 := by omega
            have hkval : k = G.grundy hwf hfin (Option.some ⁻¹' R) := by
              simpa only [Nat.xor_xor_cancel_right, Nat.zero_xor] using
                congrArg (· ^^^ G.grundy hwf hfin (Option.some ⁻¹' R)) h0
            have hRR' := avoidanceDigraph_adj_of_insert
              ((havoid R).not.mpr hR) ((havoid _).not.mpr (hpreN R ▸ hR)) hn
            exact ⟨insert none R, hRR',
              by rw [(ih _ hRR' (hpreN R ▸ hR)).1 (mem_insert none R), hpreN, hkval]⟩
    exact ⟨fun hn ↦ by simpa [Nat.xor_zero] using hstep 0 ⟨fun _ ↦ rfl, fun h ↦ absurd hn h⟩,
      fun hn ↦ hstep 1 ⟨fun h ↦ absurd h hn, fun _ ↦ rfl⟩⟩

/-- Under `Set.optionFamily`, a position `Q` containing `none` preserves the Grundy value. -/
theorem avoidanceDigraph_optionFamily_grundy_of_mem [Finite α] (C : Set (Set α)) (W : Set α)
    {Q : Set (Option α)} (hQ : ¬ W ⊆ convexityHull C (Option.some ⁻¹' Q)) (hnone : none ∈ Q) :
    (avoidanceDigraph (optionFamily C) (Option.some '' W)).grundy
        (wellFounded_flip_avoidanceDigraph _ _) (isOutLocallyFinite_avoidanceDigraph _ _) Q =
      (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
        (isOutLocallyFinite_avoidanceDigraph C W) (Option.some ⁻¹' Q) :=
  (optionFamily_grundy_aux C W Q hQ).1 hnone

/-- Under `Set.optionFamily`, a position `Q` omitting `none` increments the Grundy value by
`^^^ 1`. -/
theorem avoidanceDigraph_optionFamily_grundy_of_notMem [Finite α] (C : Set (Set α)) (W : Set α)
    {Q : Set (Option α)} (hQ : ¬ W ⊆ convexityHull C (Option.some ⁻¹' Q)) (hnone : none ∉ Q) :
    (avoidanceDigraph (optionFamily C) (Option.some '' W)).grundy
        (wellFounded_flip_avoidanceDigraph _ _) (isOutLocallyFinite_avoidanceDigraph _ _) Q =
      (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
        (isOutLocallyFinite_avoidanceDigraph C W) (Option.some ⁻¹' Q) ^^^ 1 :=
  (optionFamily_grundy_aux C W Q hQ).2 hnone

/-- Adding a single unconstrained point via `Set.optionFamily` increments `avoidanceNim` by
`^^^ 1` whenever `¬ W ⊆ convexityHull C ∅`. -/
theorem avoidanceNim_optionFamily [Finite α] {C : Set (Set α)} {W : Set α}
    (hW : ¬ W ⊆ convexityHull C ∅) :
    avoidanceNim (optionFamily C) (Option.some '' W) = avoidanceNim C W ^^^ 1 := by
  have hQ : ¬ W ⊆ convexityHull C (Option.some ⁻¹' (∅ : Set (Option α))) := by simpa using hW
  have h := avoidanceDigraph_optionFamily_grundy_of_notMem C W hQ (notMem_empty none)
  rw [avoidanceNim_def, avoidanceNim_def]; simpa using h

end TransportAndSum

/-! ### Finite Poset Downset Convex Geometries -/

section LowerSetConvexGeometry

/-- The downset (lower-set) family of a poset/preorder `(α, ≤)`. -/
def lowerSetFamily (α : Type*) [LE α] : Set (Set α) := {S : Set α | IsLowerSet S}

/-- Definitional equality for `Set.lowerSetFamily`. -/
theorem lowerSetFamily_def (α : Type*) [LE α] :
    lowerSetFamily α = {S : Set α | IsLowerSet S} := by rfl

/-- Membership characterization for `Set.lowerSetFamily`. -/
@[simp, grind =]
theorem mem_lowerSetFamily_iff {α : Type*} [LE α] {S : Set α} :
    S ∈ lowerSetFamily α ↔ IsLowerSet S := by rfl

/-- In a preorder, the convex hull with respect to `Set.lowerSetFamily α` is downward closure. -/
theorem mem_convexityHull_lowerSetFamily_iff {α : Type*} [Preorder α] {P : Set α} {y : α} :
    y ∈ convexityHull (lowerSetFamily α) P ↔ ∃ x ∈ P, y ≤ x :=
  mem_convexityHull_iff.trans ⟨fun h ↦ h (T := {z : α | ∃ x ∈ P, z ≤ x})
      (fun _ _ hba ⟨x, hxP, hxa⟩ ↦ ⟨x, hxP, hba.trans hxa⟩) fun x hxP ↦ ⟨x, hxP, le_rfl⟩,
    fun ⟨_, hxP, hyx⟩ _ hT hPT ↦ hT hyx (hPT hxP)⟩

/-- For any preorder `α`, `Set.lowerSetFamily α` is an abstract convexity family. -/
theorem isConvexityFamily_lowerSetFamily (α : Type*) [Preorder α] :
    IsConvexityFamily (lowerSetFamily α) :=
  ⟨isLowerSet_empty, isLowerSet_univ, fun _ _ hDC ↦ isLowerSet_sInter hDC,
    fun _ _ hDC _ ↦ isLowerSet_sUnion hDC⟩

/-- For any finite partial order `α`, `Set.lowerSetFamily α` is a convex geometry. -/
theorem isConvexGeometryFamily_lowerSetFamily (α : Type*) [PartialOrder α] [Finite α] :
    IsConvexGeometryFamily (lowerSetFamily α) := by
  refine (isConvexGeometryFamily_iff_hasAntiExchange
    (isConvexityFamily_lowerSetFamily α)).mpr fun S hS x y hxS hyS hxy hxH hyH ↦ ?_
  rw [mem_convexityHull_lowerSetFamily_iff] at hxH hyH
  obtain ⟨u, rfl | huS, hxu⟩ := hxH
  · obtain ⟨v, rfl | hvS, hyv⟩ := hyH
    · exact hxy (le_antisymm hxu hyv)
    · exact False.elim (hyS (mem_lowerSetFamily_iff.mp hS hyv hvS))
  · exact False.elim (hxS (mem_lowerSetFamily_iff.mp hS hxu huS))

end LowerSetConvexGeometry

/-! ### Avoidance Nim-Spectrum Conjecture and Base Cases for `k ≤ 5` -/

section SpectrumConjecture

/-- **Avoidance Nim-spectrum conjecture** (Shim, 2025, Section 6): every natural number `k` is
attained as `Set.avoidanceNim C W` for some nonempty subset `W` in a finite convex geometry
`(α, C)` over universe `u`. -/
def AvoidanceNimSpectrumConjecture.{u} : Prop :=
  ∀ k : ℕ, ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
    IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k

/-- Definitional equality for `Set.AvoidanceNimSpectrumConjecture`. -/
theorem avoidanceNimSpectrumConjecture_def.{u} :
    AvoidanceNimSpectrumConjecture.{u} =
      (∀ k : ℕ, ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
        IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k) := by rfl

/-- Logical characterization of `Set.AvoidanceNimSpectrumConjecture`. -/
@[simp, grind =]
theorem avoidanceNimSpectrumConjecture_iff.{u} :
    AvoidanceNimSpectrumConjecture.{u} ↔
      ∀ k : ℕ, ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
        IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k := by rfl

private lemma lift_avoidance_witness.{u} {k : ℕ}
    (h : ∃ (α : Type) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k) :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k := by
  obtain ⟨α, _, C, W, hCG, hW, hval⟩ := h; let e : α ≃ ULift.{u} α := Equiv.ulift.symm
  exact ⟨ULift.{u} α, inferInstance, Set.image e '' C, e '' W,
    hCG.image_equiv e, hW.image e, (avoidanceNim_congr_of_equiv C W e).trans hval⟩

/-- `Set.AvoidanceNimSpectrumConjecture` is universe-invariant and reduces to `Type 0`. -/
theorem avoidanceNimSpectrumConjecture_iff_zero.{u} :
    AvoidanceNimSpectrumConjecture.{u} ↔ AvoidanceNimSpectrumConjecture.{0} := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ lift_avoidance_witness (h k)⟩
  obtain ⟨α, _, C, W, hCG, hW, hval⟩ := h k; obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact ⟨Fin n, inferInstance, Set.image e '' C, e '' W,
    hCG.image_equiv e, hW.image e, (avoidanceNim_congr_of_equiv C W e).trans hval⟩

private lemma lift_option_succ.{u} {k : ℕ} (hxor : k ^^^ 1 = k + 1)
    (h : ∃ (α : Type) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k) :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k + 1 := by
  refine lift_avoidance_witness ?_
  obtain ⟨α, _, C, W, hCG, ⟨x, hx⟩, hk⟩ := h
  have hnot : ¬ W ⊆ convexityHull C ∅ := fun hsub ↦ by
    rw [convexityHull_empty hCG.isConvexityFamily.empty_mem] at hsub
    exact notMem_empty x (hsub hx)
  exact ⟨Option α, inferInstance, optionFamily C, Option.some '' W, hCG.optionFamily,
    ⟨Option.some x, x, hx, rfl⟩, by rw [avoidanceNim_optionFamily hnot, hk, hxor]⟩

private lemma grundy_eq_of_cert {V : Type*} {G : Digraph V}
    (hwf : WellFounded (flip G.Adj)) (hfin : G.IsOutLocallyFinite)
    (I : V → Prop) (f : V → ℕ) (hInv : ∀ ⦃s t : V⦄, I s → G.Adj s t → I t)
    (hne : ∀ ⦃s t : V⦄, I s → G.Adj s t → f t ≠ f s)
    (hlt : ∀ ⦃s : V⦄, I s → ∀ k < f s, ∃ t : V, G.Adj s t ∧ f t = k)
    {s : V} (hs : I s) : G.grundy hwf hfin s = f s := by
  induction s using hwf.induction with | h s ih =>
    refine Digraph.grundy_eq_iff.mpr ⟨fun t hst ↦ ?_, fun k hk ↦ ?_⟩
    · rw [ih t hst (hInv hs hst)]; exact hne hs hst
    · obtain ⟨t, hst, htk⟩ := hlt hs k hk; exact ⟨t, hst, (ih t hst (hInv hs hst)).trans htk⟩

@[instance_reducible]
private def bipartiteOrder {α β : Type*} (R : α → β → Prop) : PartialOrder (α ⊕ β) where
  le x y := match x, y with
    | Sum.inl a, Sum.inl a' => a = a' | Sum.inr b, Sum.inr b' => b = b'
    | Sum.inl a, Sum.inr b => R a b    | Sum.inr _, Sum.inl _ => False
  le_refl x := by cases x <;> rfl
  le_trans x y z hxy hyz := by cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by cases x <;> cases y <;> simp_all

private lemma inl_mem_hull_bipartite {α β : Type*} (R : α → β → Prop) (P : Set (α ⊕ β)) (a : α) :
    Sum.inl a ∈ @convexityHull (α ⊕ β) (@lowerSetFamily (α ⊕ β) (bipartiteOrder R).toLE) P ↔
      Sum.inl a ∈ P ∨ ∃ b : β, Sum.inr b ∈ P ∧ R a b := by
  rw [@mem_convexityHull_lowerSetFamily_iff (α ⊕ β) (bipartiteOrder R).toPreorder]
  refine ⟨fun ⟨x, hxP, hle⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases x with a' | b; exacts [Or.inl ((hle : a = a') ▸ hxP), Or.inr ⟨b, hxP, hle⟩]
  · rcases h with h | ⟨b, hb, hab⟩
    exacts [⟨Sum.inl a, h, (bipartiteOrder R).le_refl _⟩, ⟨Sum.inr b, hb, hab⟩]

private noncomputable def bmem {α : Type*} (P : Set α) (x : α) : Bool := by
  classical exact decide (x ∈ P)

private lemma bmem_eq_true {α : Type*} {P : Set α} {x : α} : bmem P x = true ↔ x ∈ P := by
  classical simp [bmem]

private lemma bmem_eq_false {α : Type*} {P : Set α} {x : α} : bmem P x = false ↔ x ∉ P := by
  classical simp [bmem]

private lemma bmem_insert_ite {α : Type*} [DecidableEq α] (P : Set α) (x y : α) :
    bmem (insert x P) y = if y = x then true else bmem P y := by
  by_cases h : y = x
  · subst h; simp [bmem_eq_true]
  · simp only [h, ↓reduceIte]; rw [Bool.eq_iff_iff]; simp [bmem_eq_true, h]

private lemma exists_avoidanceNim_eq_zero_base :
    ∃ (α : Type) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 0 := by
  refine ⟨Fin 1, inferInstance, lowerSetFamily (Fin 1), {0},
    isConvexGeometryFamily_lowerSetFamily (Fin 1), ⟨0, rfl⟩, ?_⟩
  rw [avoidanceNim_def]; refine Digraph.grundy_eq_zero_of_isSink fun Q hQ ↦ ?_
  rcases avoidanceDigraph_adj.mp hQ with ⟨_, hQW, x, _, rfl⟩
  obtain rfl : x = 0 := Subsingleton.elim x 0
  exact hQW (singleton_subset_iff.mpr (subset_convexityHull _ _ (mem_insert 0 ∅)))

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 0`. -/
theorem exists_avoidanceNim_eq_zero.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 0 :=
  lift_avoidance_witness exists_avoidanceNim_eq_zero_base

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 1`. -/
theorem exists_avoidanceNim_eq_one.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 1 :=
  lift_option_succ (by decide) exists_avoidanceNim_eq_zero_base

private lemma exists_avoidanceNim_eq_two_base :
    ∃ (α : Type) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 2 := by
  classical
  let po : PartialOrder (Fin 2 ⊕ Fin 1) := bipartiteOrder (fun a b ↦ a = 0 ∧ b = 0)
  let C := @lowerSetFamily (Fin 2 ⊕ Fin 1) po.toLE; let W := Set.range (@Sum.inl (Fin 2) (Fin 1))
  refine ⟨Fin 2 ⊕ Fin 1, inferInstance, C, W,
    @isConvexGeometryFamily_lowerSetFamily (Fin 2 ⊕ Fin 1) po inferInstance,
    ⟨Sum.inl 0, 0, rfl⟩, ?_⟩
  have hHull (P : Set (Fin 2 ⊕ Fin 1)) : (W ⊆ convexityHull C P) ↔
      ((Sum.inl 0 ∈ P ∨ Sum.inr 0 ∈ P) ∧ Sum.inl 1 ∈ P) := by
    have hfa : ∀ p : Fin 2 → Prop, (∀ a, p a) ↔ p 0 ∧ p 1 :=
      fun p ↦ ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ a ↦ by fin_cases a <;> assumption⟩
    have hex : ∀ p : Fin 1 → Prop, (∃ b, p b) ↔ p 0 :=
      fun p ↦ ⟨fun ⟨b, hb⟩ ↦ Subsingleton.elim b 0 ▸ hb, fun h ↦ ⟨0, h⟩⟩
    dsimp only [C, W]; rw [Set.range_subset_iff, hfa]
    simp only [inl_mem_hull_bipartite, hex, Fin.isValue, Fin.reduceEq, and_false, and_true,
      or_false]
  let val3 : Set (Fin 2 ⊕ Fin 1) → ℕ := fun P ↦
    if Sum.inl 1 ∈ P then 0 else if Sum.inl 0 ∈ P ∧ Sum.inr 0 ∈ P then 0
    else if Sum.inl 0 ∈ P ∨ Sum.inr 0 ∈ P then 1 else 2
  have hval : (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
      (isOutLocallyFinite_avoidanceDigraph C W) ∅ = val3 ∅ := by
    refine grundy_eq_of_cert _ _ (fun P ↦ ¬ W ⊆ convexityHull C P) val3
      (fun _ _ _ hPQ ↦ (avoidanceDigraph_adj.mp hPQ).2.1)
      (fun P Q hP hPQ ↦ ?_) (fun P hP k hk ↦ ?_) (by rw [hHull]; simp)
    · rcases avoidanceDigraph_adj.mp hPQ with ⟨_, hQ, x, _, rfl⟩; rw [hHull] at hP hQ
      rcases x with a | b <;> [fin_cases a; obtain rfl : b = 0 := Subsingleton.elim b 0] <;>
        (by_cases h1 : Sum.inl 1 ∈ P <;> by_cases h0a : Sum.inl 0 ∈ P <;>
          by_cases h0b : Sum.inr 0 ∈ P <;> simp_all [val3])
    · rw [hHull] at hP; dsimp only [val3] at hk; have hP' := (hHull P).not.mpr hP
      by_cases h1 : Sum.inl 1 ∈ P; · simp [h1] at hk
      by_cases h0a : Sum.inl 0 ∈ P <;> by_cases h0b : Sum.inr 0 ∈ P
      · simp [h1, h0a, h0b] at hk
      · obtain rfl : k = 0 := by simp [h1, h0a, h0b] at hk; omega
        exact ⟨_, avoidanceDigraph_adj_of_insert hP' (by rw [hHull]; simp [h1]) h0b,
          by simp [val3, h1, h0a]⟩
      · obtain rfl : k = 0 := by simp [h1, h0a, h0b] at hk; omega
        exact ⟨_, avoidanceDigraph_adj_of_insert hP' (by rw [hHull]; simp [h1]) h0a,
          by simp [val3, h1, h0b]⟩
      · simp only [h1, ↓reduceIte, h0a, h0b, and_self, or_self] at hk
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · exact ⟨_, avoidanceDigraph_adj_of_insert hP' (by rw [hHull]; simp [h0a, h0b]) h1,
            by simp [val3]⟩
        · exact ⟨_, avoidanceDigraph_adj_of_insert hP' (by rw [hHull]; simp [h1]) h0a,
            by simp [val3, h1, h0b]⟩
  rw [avoidanceNim_def, hval]; simp [val3]

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 2`. -/
theorem exists_avoidanceNim_eq_two.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 2 :=
  lift_avoidance_witness exists_avoidanceNim_eq_two_base

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 3`. -/
theorem exists_avoidanceNim_eq_three.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 3 :=
  lift_option_succ (by decide) exists_avoidanceNim_eq_two_base

private structure S6 where
  a0 : Bool
  a1 : Bool
  a2 : Bool
  b0 : Bool
  b1 : Bool
  b2 : Bool

private def get6 (s : S6) : Fin 6 → Bool
  | 0 => s.a0 | 1 => s.a1 | 2 => s.a2 | 3 => s.b0 | 4 => s.b1 | 5 => s.b2

private def set6 (s : S6) : Fin 6 → S6
  | 0 => { s with a0 := true } | 1 => { s with a1 := true } | 2 => { s with a2 := true }
  | 3 => { s with b0 := true } | 4 => { s with b1 := true } | 5 => { s with b2 := true }

private def elem6 : Fin 6 → Fin 3 ⊕ Fin 3
  | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inl 2
  | 3 => Sum.inr 0 | 4 => Sum.inr 1 | 5 => Sum.inr 2

private noncomputable def state6 (P : Set (Fin 3 ⊕ Fin 3)) : S6 :=
  ⟨bmem P (Sum.inl 0), bmem P (Sum.inl 1), bmem P (Sum.inl 2),
    bmem P (Sum.inr 0), bmem P (Sum.inr 1), bmem P (Sum.inr 2)⟩

private def isFull6 (s : S6) : Bool :=
  (s.a0 || s.b1 || s.b2) && (s.a1 || s.b0 || s.b1) && (s.a2 || s.b0)

private def val6 (s : S6) : ℕ :=
  let even := xor (xor s.a0 s.a1) (xor s.a2 (xor s.b0 (xor s.b1 s.b2))) == false
  match s.a0 || s.b1 || s.b2, s.a1 || s.b0 || s.b1, s.a2 || s.b0 with
  | false, false, false => 4
  | true,  false, false => if even then 2 else 3
  | false, true,  false => 2
  | true,  true,  false => if even then 0 else 1
  | true,  false, true  => if even then 1 else 0
  | false, true,  true  => if even then 1 else 0
  | _,     _,     _     => 0

private def fin6List : List (Fin 6) := [0, 1, 2, 3, 4, 5]

private def cert6Step (s : S6) : Bool :=
  if isFull6 s then true else
    (fin6List.all fun i ↦ get6 s i || isFull6 (set6 s i) || val6 (set6 s i) != val6 s) &&
      ((List.range (val6 s)).all fun k ↦
        fin6List.any fun i ↦ !get6 s i && !isFull6 (set6 s i) && val6 (set6 s i) == k)

private lemma cert6_all :
    ∀ a0 a1 a2 b0 b1 b2 : Bool, cert6Step ⟨a0, a1, a2, b0, b1, b2⟩ = true := by decide

private lemma get6_state6 (P : Set (Fin 3 ⊕ Fin 3)) (i : Fin 6) :
    get6 (state6 P) i = bmem P (elem6 i) := by fin_cases i <;> rfl

private lemma state6_insert (P : Set (Fin 3 ⊕ Fin 3)) (i : Fin 6) :
    state6 (insert (elem6 i) P) = set6 (state6 P) i := by
  fin_cases i <;> simp [state6, elem6, set6, bmem_insert_ite, Fin.ext_iff]

private lemma elem6_surj (x : Fin 3 ⊕ Fin 3) : ∃ i : Fin 6, elem6 i = x := by
  rcases x with a | b <;> [fin_cases a; fin_cases b] <;>
    (first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
      exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩)

private def rel6 (a b : Fin 3) : Prop :=
  (b = 0 ∧ (a = 1 ∨ a = 2)) ∨ (b = 1 ∧ (a = 0 ∨ a = 1)) ∨ (b = 2 ∧ a = 0)

private lemma exists_avoidanceNim_eq_four_base :
    ∃ (α : Type) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 4 := by
  classical
  let po : PartialOrder (Fin 3 ⊕ Fin 3) := bipartiteOrder rel6
  let C := @lowerSetFamily (Fin 3 ⊕ Fin 3) po.toLE; let W := Set.range (@Sum.inl (Fin 3) (Fin 3))
  refine ⟨Fin 3 ⊕ Fin 3, inferInstance, C, W,
    @isConvexGeometryFamily_lowerSetFamily (Fin 3 ⊕ Fin 3) po inferInstance,
    ⟨Sum.inl 0, 0, rfl⟩, ?_⟩
  let f : Set (Fin 3 ⊕ Fin 3) → ℕ := fun P ↦ val6 (state6 P)
  have hHull (P : Set (Fin 3 ⊕ Fin 3)) :
      (W ⊆ convexityHull C P) ↔ isFull6 (state6 P) = true := by
    have hfa : ∀ p : Fin 3 → Prop, (∀ a, p a) ↔ p 0 ∧ p 1 ∧ p 2 :=
      fun p ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ a ↦ by fin_cases a <;> assumption⟩
    have hex : ∀ p : Fin 3 → Prop, (∃ b, p b) ↔ p 0 ∨ p 1 ∨ p 2 := fun p ↦ ⟨fun ⟨b, hb⟩ ↦ by
      fin_cases b <;> (first | exact Or.inl hb | exact Or.inr (.inl hb) | exact Or.inr (.inr hb)),
      fun h ↦ by rcases h with h | h | h <;> exact ⟨_, h⟩⟩
    dsimp only [C, W]; rw [Set.range_subset_iff, hfa]
    simp only [inl_mem_hull_bipartite, hex, rel6, Fin.isValue, Fin.reduceEq, and_false, and_true,
      or_false, false_or, isFull6, state6, Bool.and_eq_true, Bool.or_eq_true, bmem_eq_true]
    tauto
  have hfFull : ∀ P, ¬ W ⊆ convexityHull C P → isFull6 (state6 P) = false := fun P hP ↦ by
    cases h : isFull6 (state6 P) <;> [rfl; exact absurd ((hHull P).mpr h) hP]
  have hcert : ∀ P, ¬ W ⊆ convexityHull C P →
      (∀ i ∈ fin6List, (get6 (state6 P) i || isFull6 (set6 (state6 P) i) ||
        val6 (set6 (state6 P) i) != val6 (state6 P)) = true) ∧
      (∀ k < val6 (state6 P), ∃ i ∈ fin6List,
        (get6 (state6 P) i = false ∧ isFull6 (set6 (state6 P) i) = false) ∧
        val6 (set6 (state6 P) i) = k) := fun P hP ↦ by
    have hc := cert6_all (state6 P).a0 (state6 P).a1 (state6 P).a2
      (state6 P).b0 (state6 P).b1 (state6 P).b2
    simpa only [cert6Step, hfFull P hP, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, List.any_eq_true, Bool.not_eq_true', beq_iff_eq] using hc
  have hval : (avoidanceDigraph C W).grundy (wellFounded_flip_avoidanceDigraph C W)
      (isOutLocallyFinite_avoidanceDigraph C W) ∅ = f ∅ := by
    refine grundy_eq_of_cert _ _ (fun P ↦ ¬ W ⊆ convexityHull C P) f
      (fun _ _ _ hPQ ↦ (avoidanceDigraph_adj.mp hPQ).2.1)
      (fun P Q hP hPQ ↦ ?_) (fun P hP k hk ↦ ?_)
      (by rw [hHull]; simp [isFull6, state6, bmem_eq_false])
    · rcases avoidanceDigraph_adj.mp hPQ with ⟨_, hQ, x, hx, rfl⟩; obtain ⟨i, rfl⟩ := elem6_surj x
      have hi := (hcert P hP).1 i (by fin_cases i <;> decide)
      simp only [Bool.or_eq_true, bne_iff_ne, get6_state6, bmem_eq_false.mpr hx,
        ← state6_insert, hfFull _ hQ] at hi
      simpa only [f, state6_insert] using hi.resolve_left (by decide)
    · obtain ⟨i, _, ⟨⟨hgi, hfi⟩, hvi⟩⟩ := (hcert P hP).2 k hk
      rw [get6_state6, bmem_eq_false] at hgi; rw [← state6_insert] at hfi
      exact ⟨insert (elem6 i) P, avoidanceDigraph_adj_of_insert hP
          (fun h ↦ Bool.false_ne_true (hfi.symm.trans ((hHull _).mp h))) hgi,
        by simpa only [f, state6_insert] using hvi⟩
  rw [avoidanceNim_def, hval]
  simp only [f, state6, bmem_eq_false.mpr (notMem_empty _), val6]; rfl

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 4`. -/
theorem exists_avoidanceNim_eq_four.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 4 :=
  lift_avoidance_witness exists_avoidanceNim_eq_four_base

/-- Existence of a finite convex geometry and nonempty `W` with `Set.avoidanceNim = 5`. -/
theorem exists_avoidanceNim_eq_five.{u} :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = 5 :=
  lift_option_succ (by decide) exists_avoidanceNim_eq_four_base

/-- Existence of finite convex geometries and nonempty target sets realizing every `k ≤ 5`. -/
theorem exists_avoidanceNim_eq_of_le_five.{u} {k : ℕ} (hk : k ≤ 5) :
    ∃ (α : Type u) (_ : Finite α) (C : Set (Set α)) (W : Set α),
      IsConvexGeometryFamily C ∧ W.Nonempty ∧ avoidanceNim C W = k := by
  interval_cases k
  exacts [exists_avoidanceNim_eq_zero, exists_avoidanceNim_eq_one, exists_avoidanceNim_eq_two,
    exists_avoidanceNim_eq_three, exists_avoidanceNim_eq_four, exists_avoidanceNim_eq_five]

end SpectrumConjecture

end Set
