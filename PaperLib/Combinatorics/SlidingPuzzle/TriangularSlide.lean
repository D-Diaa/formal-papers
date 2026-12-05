module

public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-Hole Triangular-Slide Puzzles on Simple Graphs

Reusable theory of multi-hole triangular-slide puzzles on arbitrary simple graphs
`G : SimpleGraph V`. Configurations placing tiles `T` injectively onto `V` are modeled as
embeddings `C : T ↪ V` with holes `V \ Set.range C`.

## Main declarations

- `SimpleGraph.IsTriSlideStep`, `SimpleGraph.triSlidePuzzleGraph`, `SimpleGraph.TriSlideReachable`,
  `SimpleGraph.triPermAct`, `SimpleGraph.triPermIso`, `SimpleGraph.triSlideGraphIso`,
  `SimpleGraph.triSlideTileIso`, `SimpleGraph.triPermBetween`,
  `SimpleGraph.TriSlideReachable.of_conj`, `SimpleGraph.triSlideReachable_triPermAct_iff`,
  `SimpleGraph.restrictSubboard`, `SimpleGraph.liftSubboard`, `SimpleGraph.restrictEmbedding`,
  `SimpleGraph.liftEmbedding`, `SimpleGraph.IsTriSlideStep.liftSubboard`,
  `SimpleGraph.TriSlideReachable.liftSubboard`, `SimpleGraph.TriSlideReachable.of_embedding`,
  `SimpleGraph.IsTriIsolated`, `SimpleGraph.IsTriNonIsolated`,
  `SimpleGraph.triNonIsolatedComponents`, `SimpleGraph.IsTriNonIsolated.of_triSlideReachable`,
  `SimpleGraph.mem_triNonIsolatedComponents_iff_nontrivial`, `SimpleGraph.IsTriMaximallyConnected`,
  `SimpleGraph.isTriMaximallyConnected_iff_natCard_eq_one`,
  `SimpleGraph.isTriMaximallyConnected_of_holeTransitive_and_perm`,
  `SimpleGraph.isTriMaximallyConnected_of_holeTransitive_and_swap`,
  `SimpleGraph.IsTriMaximallyConnected.of_option`, `SimpleGraph.IsTriMaximallyConnected.of_card_le`,
  `SimpleGraph.triComponentIsoOfSameRange`,
  `SimpleGraph.card_triNonIsolatedComponents_mul_eq_factorial`,
  `SimpleGraph.card_triNonIsolatedComponents_eq_factorial_div`,
  `SimpleGraph.triComponentDiameter`, `SimpleGraph.triGodsNumber`, `SimpleGraph.triBfsDepth`,
  `SimpleGraph.triGodsNumber_le_two_mul_triBfsDepth_of_iso`,
  `SimpleGraph.triGodsNumber_le_two_mul_triBfsDepth_of_meet_range`
-/

public section

namespace SimpleGraph

/-! ### 1. Triangular-Slide Steps, Puzzle Graph, and Reachability -/

section TriSlideStep
variable {V W T T' : Type*}

/-- A single legal triangular-slide move from `C₁` to `C₂` on `G`: tile `a` slides to an
unoccupied neighbor `u` forming a triangle with `C₁ a` and a second hole `w`, fixing all other
tiles. -/
def IsTriSlideStep (G : SimpleGraph V) {T : Type*} (C₁ C₂ : T ↪ V) : Prop :=
  ∃ a : T, ∃ u w : V, G.Adj (C₁ a) u ∧ G.Adj (C₁ a) w ∧ G.Adj u w ∧
    u ∉ Set.range C₁ ∧ w ∉ Set.range C₁ ∧ C₂ a = u ∧ ∀ t : T, t ≠ a → C₂ t = C₁ t

lemma isTriSlideStep_def (G : SimpleGraph V) {T : Type*} (C₁ C₂ : T ↪ V) :
    G.IsTriSlideStep C₁ C₂ = (∃ a : T, ∃ u w : V, G.Adj (C₁ a) u ∧ G.Adj (C₁ a) w ∧
      G.Adj u w ∧ u ∉ Set.range C₁ ∧ w ∉ Set.range C₁ ∧ C₂ a = u ∧
      ∀ t : T, t ≠ a → C₂ t = C₁ t) := by
  unfold IsTriSlideStep; rfl

@[simp, grind =] lemma isTriSlideStep_iff {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.IsTriSlideStep C₁ C₂ ↔ ∃ a : T, ∃ u w : V, G.Adj (C₁ a) u ∧ G.Adj (C₁ a) w ∧
      G.Adj u w ∧ u ∉ Set.range C₁ ∧ w ∉ Set.range C₁ ∧ C₂ a = u ∧
      ∀ t : T, t ≠ a → C₂ t = C₁ t := by
  unfold IsTriSlideStep; rfl

/-- Elementary triangular-slide steps are reversible along the same triangle. -/
@[symm] theorem IsTriSlideStep.symm {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (h : G.IsTriSlideStep C₁ C₂) : G.IsTriSlideStep C₂ C₁ := by
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hC₂a, hC₂rest⟩ := h
  refine ⟨a, C₁ a, w, hC₂a ▸ hau.symm, hC₂a ▸ huw, haw, ?_, ?_, rfl,
    fun t ht ↦ (hC₂rest t ht).symm⟩
  · rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact hau.ne (ht.symm.trans (hta ▸ hC₂a))
    · exact hta (C₁.injective ((hC₂rest t hta).symm.trans ht))
  · rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact huw.ne (hC₂a.symm.trans (hta ▸ ht))
    · exact hw ⟨t, (hC₂rest t hta).symm.trans ht⟩

/-- Symmetry equivalence for `SimpleGraph.IsTriSlideStep`. -/
theorem isTriSlideStep_comm {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.IsTriSlideStep C₁ C₂ ↔ G.IsTriSlideStep C₂ C₁ := ⟨IsTriSlideStep.symm, IsTriSlideStep.symm⟩

/-- `SimpleGraph.IsTriSlideStep` is irreflexive. -/
theorem not_isTriSlideStep_self {G : SimpleGraph V} {C : T ↪ V} : ¬ G.IsTriSlideStep C C := by
  rintro ⟨a, _, _, _, _, _, hu, _, hCa, _⟩; exact hu ⟨a, hCa⟩

/-- Any legal triangular-slide step connects distinct configurations. -/
theorem IsTriSlideStep.ne {G : SimpleGraph V} {C₁ C₂ : T ↪ V} (h : G.IsTriSlideStep C₁ C₂) :
    C₁ ≠ C₂ := fun hEq ↦ not_isTriSlideStep_self (hEq ▸ h)

/-- The edgeless graph `⊥` admits no triangular-slide steps. -/
@[grind .] theorem not_bot_isTriSlideStep {C₁ C₂ : T ↪ V} :
    ¬ (⊥ : SimpleGraph V).IsTriSlideStep C₁ C₂ := by
  simp only [isTriSlideStep_iff, bot_adj, false_and, exists_false, not_false_eq_true]

/-- Pushforward of triangular-slide steps along an adjacency-preserving vertex equivalence. -/
theorem IsTriSlideStep.map_equiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : V ≃ W)
    (hφ : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (φ x) (φ y)) {C₁ C₂ : T ↪ V}
    (h : G.IsTriSlideStep C₁ C₂) :
    H.IsTriSlideStep (C₁.trans φ.toEmbedding) (C₂.trans φ.toEmbedding) := by
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hC₂a, hC₂rest⟩ := h
  exact ⟨a, φ u, φ w, hφ hau, hφ haw, hφ huw, fun ⟨t, ht⟩ ↦ hu ⟨t, φ.injective ht⟩,
    fun ⟨t, ht⟩ ↦ hw ⟨t, φ.injective ht⟩, congrArg φ hC₂a, fun t ht ↦ congrArg φ (hC₂rest t ht)⟩

/-- Monotonicity of triangular-slide steps under subgraph inclusion `G ≤ H`. -/
theorem IsTriSlideStep.mono {G H : SimpleGraph V} {C₁ C₂ : T ↪ V} (hGH : G ≤ H)
    (h : G.IsTriSlideStep C₁ C₂) : H.IsTriSlideStep C₁ C₂ :=
  h.map_equiv (Equiv.refl V) fun _ _ hadj ↦ hGH hadj

private lemma iso_trans_symm_cancel {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (C : T ↪ V) : (C.trans φ.toEquiv.toEmbedding).trans φ.symm.toEquiv.toEmbedding = C := by
  ext t; simp

/-- Graph isomorphisms preserve and reflect triangular-slide steps. -/
theorem Iso.isTriSlideStep_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {C₁ C₂ : T ↪ V} :
    H.IsTriSlideStep (C₁.trans φ.toEquiv.toEmbedding) (C₂.trans φ.toEquiv.toEmbedding) ↔
      G.IsTriSlideStep C₁ C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv φ.toEquiv fun _ _ hadj ↦ φ.map_adj_iff.mpr hadj⟩
  have h' := h.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj
  rwa [iso_trans_symm_cancel, iso_trans_symm_cancel] at h'

private lemma isTriSlideStep_precomp_equiv {G : SimpleGraph V} (ψ : T' ≃ T) {C₁ C₂ : T ↪ V}
    (h : G.IsTriSlideStep C₁ C₂) :
    G.IsTriSlideStep (ψ.toEmbedding.trans C₁) (ψ.toEmbedding.trans C₂) := by
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hC₂a, hC₂rest⟩ := h
  refine ⟨ψ.symm a, u, w, by simpa using hau, by simpa using haw, huw,
    fun ⟨t, ht⟩ ↦ hu ⟨ψ t, ht⟩, fun ⟨t, ht⟩ ↦ hw ⟨ψ t, ht⟩, by simpa using hC₂a, fun t ht ↦ ?_⟩
  exact hC₂rest (ψ t) fun hEq ↦ ht (ψ.eq_symm_apply.mpr hEq)

/-- Precomposition by a tile bijection `ψ : T' ≃ T` preserves and reflects slide steps. -/
theorem isTriSlideStep_precomp_equiv_iff {G : SimpleGraph V} (ψ : T' ≃ T) {C₁ C₂ : T ↪ V} :
    G.IsTriSlideStep (ψ.toEmbedding.trans C₁) (ψ.toEmbedding.trans C₂) ↔
      G.IsTriSlideStep C₁ C₂ := by
  refine ⟨fun h ↦ ?_, isTriSlideStep_precomp_equiv ψ⟩
  have h' := isTriSlideStep_precomp_equiv ψ.symm h
  have hc₁ : ψ.symm.toEmbedding.trans (ψ.toEmbedding.trans C₁) = C₁ := by ext t; simp
  have hc₂ : ψ.symm.toEmbedding.trans (ψ.toEmbedding.trans C₂) = C₂ := by ext t; simp
  rwa [hc₁, hc₂] at h'

/-- The triangular-slide puzzle graph on `G : SimpleGraph V` with tile type `T`. -/
def triSlidePuzzleGraph (G : SimpleGraph V) (T : Type*) : SimpleGraph (T ↪ V) where
  Adj := G.IsTriSlideStep
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ not_isTriSlideStep_self h⟩

lemma triSlidePuzzleGraph_def (G : SimpleGraph V) (T : Type*) :
    G.triSlidePuzzleGraph T = SimpleGraph.mk G.IsTriSlideStep ⟨fun _ _ h ↦ h.symm⟩
      ⟨fun _ h ↦ not_isTriSlideStep_self h⟩ := by
  unfold triSlidePuzzleGraph; rfl

@[simp, grind =] lemma triSlidePuzzleGraph_adj {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    (G.triSlidePuzzleGraph T).Adj C₁ C₂ ↔ G.IsTriSlideStep C₁ C₂ := by
  unfold triSlidePuzzleGraph; rfl

/-- Multi-step triangular-slide reachability on `G`. -/
def TriSlideReachable (G : SimpleGraph V) {T : Type*} (C₁ C₂ : T ↪ V) : Prop :=
  (G.triSlidePuzzleGraph T).Reachable C₁ C₂

lemma triSlideReachable_def (G : SimpleGraph V) {T : Type*} (C₁ C₂ : T ↪ V) :
    G.TriSlideReachable C₁ C₂ = (G.triSlidePuzzleGraph T).Reachable C₁ C₂ := by
  unfold TriSlideReachable; rfl

@[simp, grind =] lemma triSlideReachable_iff {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.TriSlideReachable C₁ C₂ ↔ (G.triSlidePuzzleGraph T).Reachable C₁ C₂ := by
  unfold TriSlideReachable; rfl

/-- Reflexivity of `SimpleGraph.TriSlideReachable`. -/
@[refl] theorem TriSlideReachable.refl {G : SimpleGraph V} (C : T ↪ V) :
    G.TriSlideReachable C C := Reachable.refl C

/-- Symmetry of `SimpleGraph.TriSlideReachable`. -/
@[symm] theorem TriSlideReachable.symm {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (h : G.TriSlideReachable C₁ C₂) : G.TriSlideReachable C₂ C₁ := Reachable.symm h

/-- Transitivity of `SimpleGraph.TriSlideReachable`. -/
@[trans] theorem TriSlideReachable.trans {G : SimpleGraph V} {C₁ C₂ C₃ : T ↪ V}
    (h₁₂ : G.TriSlideReachable C₁ C₂) (h₂₃ : G.TriSlideReachable C₂ C₃) :
    G.TriSlideReachable C₁ C₃ := Reachable.trans h₁₂ h₂₃

/-- A single triangular-slide step witnesses multi-step reachability. -/
theorem TriSlideReachable.of_step {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (h : G.IsTriSlideStep C₁ C₂) : G.TriSlideReachable C₁ C₂ := Adj.reachable h

/-- Symmetry equivalence for `SimpleGraph.TriSlideReachable`. -/
theorem triSlideReachable_comm {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.TriSlideReachable C₁ C₂ ↔ G.TriSlideReachable C₂ C₁ := reachable_comm

/-- Characterization of `SimpleGraph.TriSlideReachable` via `Relation.ReflTransGen`. -/
theorem triSlideReachable_iff_reflTransGen {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.TriSlideReachable C₁ C₂ ↔ Relation.ReflTransGen G.IsTriSlideStep C₁ C₂ :=
  (G.triSlidePuzzleGraph T).reachable_iff_reflTransGen C₁ C₂

/-- Pushforward of multi-step reachability along an adjacency-preserving vertex equivalence. -/
theorem TriSlideReachable.map_equiv {G : SimpleGraph V} {H : SimpleGraph W} (φ : V ≃ W)
    (hφ : ∀ ⦃x y : V⦄, G.Adj x y → H.Adj (φ x) (φ y)) {C₁ C₂ : T ↪ V}
    (h : G.TriSlideReachable C₁ C₂) :
    H.TriSlideReachable (C₁.trans φ.toEmbedding) (C₂.trans φ.toEmbedding) := by
  rw [triSlideReachable_iff_reflTransGen] at h ⊢
  induction h with | refl => exact .refl | tail _ hstep ih => exact ih.tail (hstep.map_equiv φ hφ)

/-- Monotonicity of `SimpleGraph.TriSlideReachable` under `G ≤ H`. -/
theorem TriSlideReachable.mono {G H : SimpleGraph V} {C₁ C₂ : T ↪ V} (hGH : G ≤ H)
    (h : G.TriSlideReachable C₁ C₂) : H.TriSlideReachable C₁ C₂ :=
  h.map_equiv (Equiv.refl V) fun _ _ hadj ↦ hGH hadj

/-- On `⊥`, triangular-slide reachability reduces to equality. -/
@[grind =] theorem bot_triSlideReachable_iff {C₁ C₂ : T ↪ V} :
    (⊥ : SimpleGraph V).TriSlideReachable C₁ C₂ ↔ C₁ = C₂ := by
  rw [triSlideReachable_iff_reflTransGen]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ .refl⟩
  induction h with | refl => rfl | tail _ hstep _ => exact (not_bot_isTriSlideStep hstep).elim

/-- Graph isomorphisms preserve and reflect multi-step triangular-slide reachability. -/
theorem Iso.triSlideReachable_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {C₁ C₂ : T ↪ V} :
    H.TriSlideReachable (C₁.trans φ.toEquiv.toEmbedding) (C₂.trans φ.toEquiv.toEmbedding) ↔
      G.TriSlideReachable C₁ C₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_equiv φ.toEquiv fun _ _ hadj ↦ φ.map_adj_iff.mpr hadj⟩
  have h' := h.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj
  rwa [iso_trans_symm_cancel, iso_trans_symm_cancel] at h'

/-- Restricting a reachable trajectory along a tile embedding `ι : T' ↪ T` yields a valid
reachability trajectory on `T'`. -/
theorem TriSlideReachable.precomp_embedding {G : SimpleGraph V} (ι : T' ↪ T) {C₁ C₂ : T ↪ V}
    (h : G.TriSlideReachable C₁ C₂) : G.TriSlideReachable (ι.trans C₁) (ι.trans C₂) := by
  classical
  rw [triSlideReachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact .refl
  | @tail C C' _ hstep ih =>
    obtain ⟨a, u, w, hau, haw, huw, hu, hw, hC'a, hC'rest⟩ := hstep
    by_cases ha : ∃ t' : T', ι t' = a
    · obtain ⟨t', rfl⟩ := ha
      exact ih.tail ⟨t', u, w, hau, haw, huw, fun ⟨s, hs⟩ ↦ hu ⟨ι s, hs⟩,
        fun ⟨s, hs⟩ ↦ hw ⟨ι s, hs⟩, hC'a, fun t ht ↦ hC'rest (ι t) fun hEq ↦ ht (ι.injective hEq)⟩
    · have hEq : ι.trans C = ι.trans C' := by
        ext t'; exact (hC'rest (ι t') fun h ↦ ha ⟨t', h⟩).symm
      rwa [← hEq]
end TriSlideStep

/-! ### 2. Tile Permutation Action, Isomorphisms, and Conjugation Lemma -/
section TilePermutationAndTransport
variable {V W T T' : Type*}
/-- Left group action of `Equiv.Perm T` on `T ↪ V` by label permutation: `C (σ.symm t)`. -/
def triPermAct (σ : Equiv.Perm T) (C : T ↪ V) : T ↪ V := σ.symm.toEmbedding.trans C

lemma triPermAct_def (σ : Equiv.Perm T) (C : T ↪ V) :
    triPermAct σ C = σ.symm.toEmbedding.trans C := by
  unfold triPermAct; rfl

@[simp, grind =] lemma triPermAct_apply (σ : Equiv.Perm T) (C : T ↪ V) (t : T) :
    triPermAct σ C t = C (σ.symm t) := by
  unfold triPermAct; rfl

@[simp] lemma triPermAct_one (C : T ↪ V) : triPermAct (1 : Equiv.Perm T) C = C := by
  ext t; change C ((1 : Equiv.Perm T)⁻¹ t) = C t; simp

/-- Associativity of `SimpleGraph.triPermAct`. -/
theorem triPermAct_mul (σ τ : Equiv.Perm T) (C : T ↪ V) :
    triPermAct (σ * τ) C = triPermAct σ (triPermAct τ C) := by
  ext t; change C ((σ * τ)⁻¹ t) = C (τ⁻¹ (σ⁻¹ t)); simp

@[simp] lemma range_triPermAct (σ : Equiv.Perm T) (C : T ↪ V) :
    Set.range (triPermAct σ C) = Set.range C := by
  ext v; simp only [Set.mem_range, triPermAct_apply]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ.symm t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simp [ht]⟩⟩

/-- Automorphism of `G.triSlidePuzzleGraph T` induced by `σ : Equiv.Perm T`. -/
def triPermIso (G : SimpleGraph V) (σ : Equiv.Perm T) :
    G.triSlidePuzzleGraph T ≃g G.triSlidePuzzleGraph T where
  toFun := triPermAct σ; invFun := triPermAct σ⁻¹
  left_inv C := by rw [← triPermAct_mul, inv_mul_cancel, triPermAct_one]
  right_inv C := by rw [← triPermAct_mul, mul_inv_cancel, triPermAct_one]
  map_rel_iff' := isTriSlideStep_precomp_equiv_iff σ.symm

lemma triPermIso_def (G : SimpleGraph V) (σ : Equiv.Perm T) :
    (G.triPermIso σ : (T ↪ V) → (T ↪ V)) = triPermAct σ := by
  unfold triPermIso; rfl

@[simp] lemma triPermIso_apply (G : SimpleGraph V) (σ : Equiv.Perm T) (C : T ↪ V) :
    G.triPermIso σ C = triPermAct σ C := by
  unfold triPermIso; rfl

@[simp] lemma triPermIso_symm_apply (G : SimpleGraph V) (σ : Equiv.Perm T) (C : T ↪ V) :
    (G.triPermIso σ).symm C = triPermAct σ⁻¹ C := by
  unfold triPermIso; rfl

/-- Graph isomorphism between puzzle graphs induced by `φ : G ≃g H`. -/
def triSlideGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (T : Type*) :
    G.triSlidePuzzleGraph T ≃g H.triSlidePuzzleGraph T where
  toFun C := C.trans φ.toEquiv.toEmbedding; invFun C := C.trans φ.symm.toEquiv.toEmbedding
  left_inv C := by ext t; simp
  right_inv C := by ext t; simp
  map_rel_iff' := Iso.isTriSlideStep_iff φ

@[simp] lemma triSlideGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (T : Type*) (C : T ↪ V) : triSlideGraphIso φ T C = C.trans φ.toEquiv.toEmbedding := by
  unfold triSlideGraphIso; rfl

@[simp] lemma triSlideGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (T : Type*) (C : T ↪ W) :
    (triSlideGraphIso φ T).symm C = C.trans φ.symm.toEquiv.toEmbedding := by
  unfold triSlideGraphIso; rfl

/-- Graph isomorphism between puzzle graphs induced by a tile bijection `ψ : T ≃ T'`. -/
def triSlideTileIso (G : SimpleGraph V) (ψ : T ≃ T') :
    G.triSlidePuzzleGraph T ≃g G.triSlidePuzzleGraph T' where
  toFun C := ψ.symm.toEmbedding.trans C; invFun C := ψ.toEmbedding.trans C
  left_inv C := by ext t; simp
  right_inv C := by ext t'; simp
  map_rel_iff' := isTriSlideStep_precomp_equiv_iff ψ.symm

@[simp] lemma triSlideTileIso_apply (G : SimpleGraph V) (ψ : T ≃ T') (C : T ↪ V) :
    G.triSlideTileIso ψ C = ψ.symm.toEmbedding.trans C := by
  unfold triSlideTileIso; rfl

@[simp] lemma triSlideTileIso_symm_apply (G : SimpleGraph V) (ψ : T ≃ T') (C : T' ↪ V) :
    (G.triSlideTileIso ψ).symm C = ψ.toEmbedding.trans C := by
  unfold triSlideTileIso; rfl

/-- Label-permutation invariance of triangular-slide reachability. -/
theorem triSlideReachable_triPermAct_iff {G : SimpleGraph V} (σ : Equiv.Perm T)
    {C₁ C₂ : T ↪ V} :
    G.TriSlideReachable (triPermAct σ C₁) (triPermAct σ C₂) ↔ G.TriSlideReachable C₁ C₂ :=
  (G.triPermIso σ).reachable_iff

/-- **Conjugation Lemma**: if `C` reaches `C₁` and `triPermAct σ C₁`, then `C` reaches
`triPermAct σ C`. -/
theorem TriSlideReachable.of_conj {G : SimpleGraph V} {C C₁ : T ↪ V} {σ : Equiv.Perm T}
    (h₁ : G.TriSlideReachable C C₁) (h₂ : G.TriSlideReachable C (triPermAct σ C₁)) :
    G.TriSlideReachable C (triPermAct σ C) :=
  h₂.trans ((triSlideReachable_triPermAct_iff σ).mpr h₁.symm)

/-- Canonical permutation `σ : Equiv.Perm T` with `triPermAct σ C₁ = C₂` when
`Set.range C₁ = Set.range C₂`. -/
noncomputable def triPermBetween {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂) :
    Equiv.Perm T :=
  (Equiv.ofInjective C₁ C₁.injective).trans
    ((Set.equivOfEq h).trans (Equiv.ofInjective C₂ C₂.injective).symm)

lemma triPermBetween_def {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂) :
    triPermBetween h = (Equiv.ofInjective C₁ C₁.injective).trans
      ((Set.equivOfEq h).trans (Equiv.ofInjective C₂ C₂.injective).symm) := by
  unfold triPermBetween; rfl

/-- Applying `triPermBetween h` to `C₁` via `triPermAct` yields `C₂`. -/
theorem triPermAct_triPermBetween {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂) :
    triPermAct (triPermBetween h) C₁ = C₂ := by
  ext t; exact congrArg Subtype.val
    ((Equiv.ofInjective C₁ C₁.injective).apply_symm_apply ⟨C₂ t, h ▸ ⟨t, rfl⟩⟩)

/-- Direct evaluation `C₂ (triPermBetween h t) = C₁ t`. -/
theorem apply_triPermBetween {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂) (t : T) :
    C₂ (triPermBetween h t) = C₁ t :=
  congrArg Subtype.val ((Equiv.ofInjective C₂ C₂.injective).apply_symm_apply ⟨C₁ t, h ▸ ⟨t, rfl⟩⟩)

/-- Inverse evaluation `C₁ ((triPermBetween h).symm t) = C₂ t`. -/
theorem apply_symm_triPermBetween {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂) (t : T) :
    C₁ ((triPermBetween h).symm t) = C₂ t := DFunLike.congr_fun (triPermAct_triPermBetween h) t

/-- Uniqueness of the tile permutation sending `C₁` to `C₂` via `triPermAct`. -/
theorem eq_triPermBetween_of_triPermAct_eq {C₁ C₂ : T ↪ V} (h : Set.range C₁ = Set.range C₂)
    {σ : Equiv.Perm T} (hσ : triPermAct σ C₁ = C₂) : σ = triPermBetween h := by
  have hsymm : σ.symm = (triPermBetween h).symm := by
    ext t; exact C₁.injective ((DFunLike.congr_fun hσ t).trans (apply_symm_triPermBetween h t).symm)
  exact Equiv.symm_bijective.injective hsymm
end TilePermutationAndTransport

/-! ### 3. Sub-Board Restriction and Lifting -/

section SubboardLifting
variable {V W T : Type*}

/-- Restrict `C : T ↪ V` to the tiles placed inside `S : Set V`. -/
def restrictSubboard (C : T ↪ V) (S : Set V) : {t : T // C t ∈ S} ↪ S where
  toFun t := ⟨C t.1, t.2⟩
  inj' _ _ h := Subtype.ext (C.injective (congrArg Subtype.val h))

lemma restrictSubboard_def (C : T ↪ V) (S : Set V) :
    (restrictSubboard C S : {t : T // C t ∈ S} → S) = fun t ↦ ⟨C t.1, t.2⟩ := by
  unfold restrictSubboard; rfl

@[simp, grind =] lemma restrictSubboard_apply (C : T ↪ V) (S : Set V) (t : {t : T // C t ∈ S}) :
    restrictSubboard C S t = ⟨C t.1, t.2⟩ := by
  unfold restrictSubboard; rfl

/-- Lift `D : {t : T // C t ∈ S} ↪ S` back to `T ↪ V`, fixing tiles outside `S`. -/
noncomputable def liftSubboard (C : T ↪ V) (S : Set V) (D : {t : T // C t ∈ S} ↪ S) : T ↪ V where
  toFun t :=
    let _ := Classical.propDecidable (C t ∈ S)
    if ht : C t ∈ S then (D ⟨t, ht⟩).1 else C t
  inj' := by
    classical
    intro t₁ t₂ h
    by_cases h₁ : C t₁ ∈ S <;> by_cases h₂ : C t₂ ∈ S <;> simp only [h₁, h₂, ↓reduceDIte] at h
    · exact congrArg Subtype.val (D.injective (Subtype.ext h))
    · exact (h₂ (h ▸ (D ⟨t₁, h₁⟩).2)).elim
    · exact (h₁ (h.symm ▸ (D ⟨t₂, h₂⟩).2)).elim
    · exact C.injective h

lemma liftSubboard_def (C : T ↪ V) (S : Set V) (D : {t : T // C t ∈ S} ↪ S) (t : T) :
    liftSubboard C S D t =
      let _ := Classical.propDecidable (C t ∈ S)
      if ht : C t ∈ S then (D ⟨t, ht⟩).1 else C t := by
  unfold liftSubboard; rfl

/-- Evaluating `SimpleGraph.liftSubboard` on a tile inside `S`. -/
theorem liftSubboard_apply_of_mem {C : T ↪ V} {S : Set V} {D : {t : T // C t ∈ S} ↪ S} {t : T}
    (ht : C t ∈ S) : liftSubboard C S D t = (D ⟨t, ht⟩).1 := by rw [liftSubboard_def]; simp [ht]

/-- Evaluating `SimpleGraph.liftSubboard` on a tile outside `S`. -/
theorem liftSubboard_apply_of_notMem {C : T ↪ V} {S : Set V} {D : {t : T // C t ∈ S} ↪ S} {t : T}
    (ht : C t ∉ S) : liftSubboard C S D t = C t := by rw [liftSubboard_def]; simp [ht]

/-- Lifting `restrictSubboard C S` recovers `C`. -/
@[simp] theorem liftSubboard_restrictSubboard (C : T ↪ V) (S : Set V) :
    liftSubboard C S (restrictSubboard C S) = C := by
  classical
  ext t
  by_cases ht : C t ∈ S <;> simp [liftSubboard_apply_of_mem, liftSubboard_apply_of_notMem, ht]

/-- Occupied vertex set of `liftSubboard C S D`. -/
theorem range_liftSubboard (C : T ↪ V) (S : Set V) (D : {t : T // C t ∈ S} ↪ S) :
    Set.range (liftSubboard C S D) = (Subtype.val '' Set.range D) ∪ (Set.range C \ S) := by
  classical
  ext v; simp only [Set.mem_range, Set.mem_union, Set.mem_image, Set.mem_sdiff]
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : C t ∈ S
    · exact Or.inl ⟨D ⟨t, ht⟩, ⟨⟨t, ht⟩, rfl⟩, (liftSubboard_apply_of_mem ht).symm⟩
    · exact Or.inr ⟨⟨t, (liftSubboard_apply_of_notMem ht).symm⟩,
        by rwa [liftSubboard_apply_of_notMem ht]⟩
  · rintro (⟨u, ⟨⟨t, ht⟩, rfl⟩, rfl⟩ | ⟨⟨t, rfl⟩, ht⟩)
    · exact ⟨t, liftSubboard_apply_of_mem ht⟩
    · exact ⟨t, liftSubboard_apply_of_notMem ht⟩

private lemma notMem_range_liftSubboard_of_mem {C : T ↪ V} {S : Set V}
    {D : {t : T // C t ∈ S} ↪ S} {u : S} (hu : u ∉ Set.range D) :
    u.1 ∉ Set.range (liftSubboard C S D) := by
  rw [range_liftSubboard]; rintro (⟨v, hv, hvu⟩ | ⟨_, hnot⟩)
  · exact hu (Subtype.ext hvu ▸ hv)
  · exact hnot u.2

/-- A single triangular-slide step in `G.induce S` lifts to `G` via `liftSubboard`. -/
theorem IsTriSlideStep.liftSubboard {G : SimpleGraph V} (C : T ↪ V) (S : Set V)
    {D₁ D₂ : {t : T // C t ∈ S} ↪ S} (h : (G.induce S).IsTriSlideStep D₁ D₂) :
    G.IsTriSlideStep (liftSubboard C S D₁) (liftSubboard C S D₂) := by
  classical
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hD₂a, hD₂rest⟩ := h
  refine ⟨a.1, u.1, w.1, ?_, ?_, huw, notMem_range_liftSubboard_of_mem hu,
    notMem_range_liftSubboard_of_mem hw, ?_, fun t ht ↦ ?_⟩
  · rwa [liftSubboard_apply_of_mem a.2]
  · rwa [liftSubboard_apply_of_mem a.2]
  · rw [liftSubboard_apply_of_mem a.2, hD₂a]
  · by_cases hmem : C t ∈ S
    · rw [liftSubboard_apply_of_mem hmem, liftSubboard_apply_of_mem hmem]
      exact congrArg Subtype.val (hD₂rest ⟨t, hmem⟩ fun hEq ↦ ht (congrArg Subtype.val hEq))
    · rw [liftSubboard_apply_of_notMem hmem, liftSubboard_apply_of_notMem hmem]

/-- Multi-step reachability in `G.induce S` lifts via `liftSubboard`. -/
theorem TriSlideReachable.liftSubboard_of_reachable {G : SimpleGraph V} (C : T ↪ V) (S : Set V)
    {D₁ D₂ : {t : T // C t ∈ S} ↪ S} (h : (G.induce S).TriSlideReachable D₁ D₂) :
    G.TriSlideReachable (liftSubboard C S D₁) (liftSubboard C S D₂) := by
  rw [triSlideReachable_iff_reflTransGen] at h ⊢
  induction h with | refl => exact .refl | tail _ hs ih => exact ih.tail (hs.liftSubboard C S)

/-- **Sub-board Lifting Lemma**: reachability in `G.induce S` from `restrictSubboard C S`
lifts to `G` starting from `C` while fixing tiles outside `S`. -/
theorem TriSlideReachable.liftSubboard {G : SimpleGraph V} {C : T ↪ V} {S : Set V}
    {D : {t : T // C t ∈ S} ↪ S} (h : (G.induce S).TriSlideReachable (restrictSubboard C S) D) :
    G.TriSlideReachable C (liftSubboard C S D) := by
  simpa only [liftSubboard_restrictSubboard] using h.liftSubboard_of_reachable C S

/-- Restrict `C : T ↪ V` along a graph embedding `φ : H ↪g G` to tiles in `Set.range φ`. -/
noncomputable def restrictEmbedding {H : SimpleGraph W} {G : SimpleGraph V} (C : T ↪ V)
    (φ : H ↪g G) : {t : T // C t ∈ Set.range φ} ↪ W :=
  (restrictSubboard C (Set.range φ)).trans φ.isoInduceRange.symm.toEquiv.toEmbedding

/-- Lift `D : {t : T // C t ∈ Set.range φ} ↪ W` along `φ : H ↪g G` back to `T ↪ V`. -/
noncomputable def liftEmbedding {H : SimpleGraph W} {G : SimpleGraph V} (C : T ↪ V) (φ : H ↪g G)
    (D : {t : T // C t ∈ Set.range φ} ↪ W) : T ↪ V :=
  liftSubboard C (Set.range φ) (D.trans φ.isoInduceRange.toEquiv.toEmbedding)

/-- Evaluating `SimpleGraph.liftEmbedding` on a tile inside `Set.range φ`. -/
theorem liftEmbedding_apply_of_mem {H : SimpleGraph W} {G : SimpleGraph V} {C : T ↪ V}
    {φ : H ↪g G} {D : {t : T // C t ∈ Set.range φ} ↪ W} {t : T} (ht : C t ∈ Set.range φ) :
    liftEmbedding C φ D t = φ (D ⟨t, ht⟩) := liftSubboard_apply_of_mem ht

/-- Evaluating `SimpleGraph.liftEmbedding` on a tile outside `Set.range φ`. -/
theorem liftEmbedding_apply_of_notMem {H : SimpleGraph W} {G : SimpleGraph V} {C : T ↪ V}
    {φ : H ↪g G} {D : {t : T // C t ∈ Set.range φ} ↪ W} {t : T} (ht : C t ∉ Set.range φ) :
    liftEmbedding C φ D t = C t := liftSubboard_apply_of_notMem ht

/-- Lifting `restrictEmbedding C φ` recovers `C`. -/
@[simp] theorem liftEmbedding_restrictEmbedding {H : SimpleGraph W} {G : SimpleGraph V} (C : T ↪ V)
    (φ : H ↪g G) : liftEmbedding C φ (restrictEmbedding C φ) = C := by
  have hsub : (restrictEmbedding C φ).trans φ.isoInduceRange.toEquiv.toEmbedding =
      restrictSubboard C (Set.range φ) := by ext t; simp [restrictEmbedding]
  rw [liftEmbedding, hsub, liftSubboard_restrictSubboard]

/-- Single-step lifting along an induced graph embedding `φ : H ↪g G`. -/
theorem IsTriSlideStep.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} (C : T ↪ V)
    (φ : H ↪g G) {D₁ D₂ : {t : T // C t ∈ Set.range φ} ↪ W} (h : H.IsTriSlideStep D₁ D₂) :
    G.IsTriSlideStep (liftEmbedding C φ D₁) (liftEmbedding C φ D₂) :=
  ((Iso.isTriSlideStep_iff φ.isoInduceRange).mpr h).liftSubboard C (Set.range φ)

/-- **Embedding Sub-board Lifting**: reachability in `H` from `restrictEmbedding C φ` lifts
along `φ : H ↪g G` to `G` starting from `C`. -/
theorem TriSlideReachable.of_embedding {H : SimpleGraph W} {G : SimpleGraph V} {C : T ↪ V}
    {φ : H ↪g G} {D : {t : T // C t ∈ Set.range φ} ↪ W}
    (h : H.TriSlideReachable (restrictEmbedding C φ) D) :
    G.TriSlideReachable C (liftEmbedding C φ D) := by
  have hsub : (restrictEmbedding C φ).trans φ.isoInduceRange.toEquiv.toEmbedding =
      restrictSubboard C (Set.range φ) := by ext t; simp [restrictEmbedding]
  exact (hsub ▸ (Iso.triSlideReachable_iff φ.isoInduceRange).mpr h).liftSubboard
end SubboardLifting

/-! ### 4. Isolated and Non-Isolated Configurations -/

section IsolatedAndComponents
variable {V T : Type*}

/-- A configuration `C : T ↪ V` is isolated in `G` if no triangular-slide move is possible. -/
def IsTriIsolated (G : SimpleGraph V) {T : Type*} (C : T ↪ V) : Prop :=
  ∀ C' : T ↪ V, ¬ G.IsTriSlideStep C C'

lemma isTriIsolated_def (G : SimpleGraph V) {T : Type*} (C : T ↪ V) :
    G.IsTriIsolated C = ∀ C' : T ↪ V, ¬ G.IsTriSlideStep C C' := by
  unfold IsTriIsolated; rfl

@[simp, grind =] lemma isTriIsolated_iff {G : SimpleGraph V} {C : T ↪ V} :
    G.IsTriIsolated C ↔ ∀ C' : T ↪ V, ¬ G.IsTriSlideStep C C' := by
  unfold IsTriIsolated; rfl

/-- A configuration `C : T ↪ V` is non-isolated in `G` if some triangular-slide move exists. -/
def IsTriNonIsolated (G : SimpleGraph V) {T : Type*} (C : T ↪ V) : Prop :=
  ∃ C' : T ↪ V, G.IsTriSlideStep C C'

lemma isTriNonIsolated_def (G : SimpleGraph V) {T : Type*} (C : T ↪ V) :
    G.IsTriNonIsolated C = ∃ C' : T ↪ V, G.IsTriSlideStep C C' := by
  unfold IsTriNonIsolated; rfl

@[simp, grind =] lemma isTriNonIsolated_iff {G : SimpleGraph V} {C : T ↪ V} :
    G.IsTriNonIsolated C ↔ ∃ C' : T ↪ V, G.IsTriSlideStep C C' := by
  unfold IsTriNonIsolated; rfl

/-- Non-isolation is the negation of `SimpleGraph.IsTriIsolated`. -/
theorem isTriNonIsolated_iff_not_isTriIsolated {G : SimpleGraph V} {C : T ↪ V} :
    G.IsTriNonIsolated C ↔ ¬ G.IsTriIsolated C := by simp [IsTriNonIsolated, IsTriIsolated]

/-- A configuration is non-isolated iff some tile forms a triangle with two holes. -/
theorem isTriNonIsolated_iff_exists_triangle {G : SimpleGraph V} {C : T ↪ V} :
    G.IsTriNonIsolated C ↔ ∃ a : T, ∃ u w : V, G.Adj (C a) u ∧ G.Adj (C a) w ∧ G.Adj u w ∧
      u ∉ Set.range C ∧ w ∉ Set.range C := by
  classical
  refine ⟨fun ⟨_, a, u, w, h⟩ ↦ ⟨a, u, w, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, ?_⟩
  rintro ⟨a, u, w, hau, haw, huw, hu, hw⟩
  let C' : T ↪ V :=
    { toFun t := if t = a then u else C t
      inj' t₁ t₂ h := by
        by_cases h₁ : t₁ = a <;> by_cases h₂ : t₂ = a <;> simp only [h₁, h₂, ↓reduceIte] at h
        exacts [h₁.trans h₂.symm, (hu ⟨t₂, h.symm⟩).elim, (hu ⟨t₁, h⟩).elim, C.injective h] }
  refine ⟨C', a, u, w, hau, haw, huw, hu, hw, ?_, fun t ht ↦ ?_⟩
  · change (if a = a then u else C a) = u; simp
  · change (if t = a then u else C t) = C t; simp [ht]

/-- Non-isolation depends only on the occupied vertex set `Set.range C`. -/
theorem isTriNonIsolated_of_range_eq {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (hrange : Set.range C₁ = Set.range C₂) (h : G.IsTriNonIsolated C₁) :
    G.IsTriNonIsolated C₂ := by
  rw [isTriNonIsolated_iff_exists_triangle] at h ⊢
  obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := h
  obtain ⟨b, hb⟩ : C₁ a ∈ Set.range C₂ := hrange ▸ ⟨a, rfl⟩
  exact ⟨b, u, w, hb ▸ hau, hb ▸ haw, huw, hrange ▸ hu, hrange ▸ hw⟩

/-- Reachability preserves non-isolation. -/
theorem IsTriNonIsolated.of_triSlideReachable {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (hr : G.TriSlideReachable C₁ C₂) (h₁ : G.IsTriNonIsolated C₁) :
    G.IsTriNonIsolated C₂ := by
  rw [triSlideReachable_iff_reflTransGen] at hr
  induction hr with | refl => exact h₁ | tail _ hstep _ => exact ⟨_, hstep.symm⟩

/-- Reachable configurations have equivalent non-isolation status. -/
theorem TriSlideReachable.isTriNonIsolated_iff {G : SimpleGraph V} {C₁ C₂ : T ↪ V}
    (hr : G.TriSlideReachable C₁ C₂) : G.IsTriNonIsolated C₁ ↔ G.IsTriNonIsolated C₂ :=
  ⟨IsTriNonIsolated.of_triSlideReachable hr, IsTriNonIsolated.of_triSlideReachable hr.symm⟩

/-- Connected components of `G.triSlidePuzzleGraph T` containing non-isolated configurations. -/
def triNonIsolatedComponents (G : SimpleGraph V) (T : Type*) :
    Set (G.triSlidePuzzleGraph T).ConnectedComponent := {S | ∃ C ∈ S.supp, G.IsTriNonIsolated C}

lemma triNonIsolatedComponents_def (G : SimpleGraph V) (T : Type*) :
    G.triNonIsolatedComponents T = {S | ∃ C ∈ S.supp, G.IsTriNonIsolated C} := by
  unfold triNonIsolatedComponents; rfl

/-- Membership characterization for `SimpleGraph.triNonIsolatedComponents`. -/
theorem mem_triNonIsolatedComponents_iff {G : SimpleGraph V}
    {S : (G.triSlidePuzzleGraph T).ConnectedComponent} :
    S ∈ G.triNonIsolatedComponents T ↔ ∃ C ∈ S.supp, G.IsTriNonIsolated C := by
  unfold triNonIsolatedComponents; rfl

/-- Every configuration in a component of `triNonIsolatedComponents G T` is non-isolated. -/
theorem mem_triNonIsolatedComponents_iff_forall {G : SimpleGraph V}
    {S : (G.triSlidePuzzleGraph T).ConnectedComponent} :
    S ∈ G.triNonIsolatedComponents T ↔ ∀ C ∈ S.supp, G.IsTriNonIsolated C := by
  refine ⟨fun ⟨C₀, hC₀, hnon⟩ C hC ↦
    IsTriNonIsolated.of_triSlideReachable (S.reachable_of_mem_supp hC₀ hC) hnon, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := S.nonempty_supp; exact ⟨C, hC, h C hC⟩

@[simp] lemma mk_mem_triNonIsolatedComponents_iff {G : SimpleGraph V} {C : T ↪ V} :
    (G.triSlidePuzzleGraph T).connectedComponentMk C ∈ G.triNonIsolatedComponents T ↔
      G.IsTriNonIsolated C := by
  rw [mem_triNonIsolatedComponents_iff_forall]
  exact ⟨fun h ↦ h C rfl, fun h _ hC' ↦
    IsTriNonIsolated.of_triSlideReachable (ConnectedComponent.exact hC'.symm) h⟩

/-- A component is non-isolated iff its support has at least two distinct configurations. -/
theorem mem_triNonIsolatedComponents_iff_nontrivial {G : SimpleGraph V}
    {S : (G.triSlidePuzzleGraph T).ConnectedComponent} :
    S ∈ G.triNonIsolatedComponents T ↔ S.supp.Nontrivial := by
  constructor
  · rintro ⟨C, hC, C', hstep⟩; exact ⟨C, hC, C', S.mem_supp_of_adj_mem_supp hC hstep, hstep.ne⟩
  · rintro ⟨C₁, hC₁, C₂, hC₂, hne⟩
    obtain ⟨p⟩ := S.reachable_of_mem_supp hC₁ hC₂
    exact ⟨C₁, hC₁, _, p.adj_snd (Walk.not_nil_of_ne hne)⟩
end IsolatedAndComponents

/-! ### 5. Maximal Connectivity and Virtual-Tile Monotonicity -/

section MaximalConnectivity
variable {V W T T' T₁ T₂ : Type*}

/-- A graph `G` with tile type `T` is maximally connected if it admits a non-isolated
configuration and all non-isolated configurations lie in one connected component. -/
def IsTriMaximallyConnected (G : SimpleGraph V) (T : Type*) : Prop :=
  (∃ C : T ↪ V, G.IsTriNonIsolated C) ∧
    ∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.IsTriNonIsolated C₂ → G.TriSlideReachable C₁ C₂

lemma isTriMaximallyConnected_def (G : SimpleGraph V) (T : Type*) :
    G.IsTriMaximallyConnected T = ((∃ C : T ↪ V, G.IsTriNonIsolated C) ∧
      ∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.IsTriNonIsolated C₂ →
        G.TriSlideReachable C₁ C₂) := by
  unfold IsTriMaximallyConnected; rfl

/-- Maximal connectivity is equivalent to having a unique non-isolated connected component. -/
theorem isTriMaximallyConnected_iff_natCard_eq_one (G : SimpleGraph V) (T : Type*) :
    G.IsTriMaximallyConnected T ↔ Nat.card (G.triNonIsolatedComponents T) = 1 := by
  rw [Nat.card_eq_one_iff_unique, subsingleton_iff, nonempty_subtype]
  constructor
  · rintro ⟨⟨C, hC⟩, hall⟩
    refine ⟨?_, (G.triSlidePuzzleGraph T).connectedComponentMk C,
      mk_mem_triNonIsolatedComponents_iff.mpr hC⟩
    rintro ⟨S₁, C₁, hC₁, hn₁⟩ ⟨S₂, C₂, hC₂, hn₂⟩
    have hmk₁ : (G.triSlidePuzzleGraph T).connectedComponentMk C₁ = S₁ := hC₁
    have hmk₂ : (G.triSlidePuzzleGraph T).connectedComponentMk C₂ = S₂ := hC₂
    exact Subtype.ext (hmk₁ ▸ hmk₂ ▸ ConnectedComponent.sound (hall C₁ C₂ hn₁ hn₂))
  · rintro ⟨hsub, _, C₀, _, hC₀⟩
    refine ⟨⟨C₀, hC₀⟩, fun C₁ C₂ hn₁ hn₂ ↦ ConnectedComponent.exact (congrArg Subtype.val
      (hsub ⟨_, mk_mem_triNonIsolatedComponents_iff.mpr hn₁⟩
        ⟨_, mk_mem_triNonIsolatedComponents_iff.mpr hn₂⟩))⟩

private lemma isTriNonIsolated_map_graphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {C : T ↪ V} : H.IsTriNonIsolated (C.trans φ.toEquiv.toEmbedding) ↔ G.IsTriNonIsolated C := by
  refine ⟨fun ⟨C', hs⟩ ↦ ?_, fun ⟨C', hs⟩ ↦ ⟨_, (Iso.isTriSlideStep_iff φ).mpr hs⟩⟩
  have hEq : C' = (C'.trans φ.symm.toEquiv.toEmbedding).trans φ.toEquiv.toEmbedding := by ext; simp
  exact ⟨_, (Iso.isTriSlideStep_iff φ).mp (hEq ▸ hs)⟩

/-- Maximal connectivity is preserved by graph isomorphisms. -/
theorem IsTriMaximallyConnected.of_graphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : G.IsTriMaximallyConnected T) : H.IsTriMaximallyConnected T := by
  obtain ⟨⟨C₀, hC₀⟩, hall⟩ := h
  refine ⟨⟨C₀.trans φ.toEquiv.toEmbedding, (isTriNonIsolated_map_graphIso φ).mpr hC₀⟩,
    fun C₁ C₂ hn₁ hn₂ ↦ ?_⟩
  have hEq : ∀ D : T ↪ W, D = (D.trans φ.symm.toEquiv.toEmbedding).trans φ.toEquiv.toEmbedding :=
    fun D ↦ by ext; simp
  rw [hEq C₁] at hn₁; rw [hEq C₂] at hn₂; rw [hEq C₁, hEq C₂, Iso.triSlideReachable_iff φ]
  exact hall _ _ ((isTriNonIsolated_map_graphIso φ).mp hn₁)
    ((isTriNonIsolated_map_graphIso φ).mp hn₂)

private lemma isTriNonIsolated_precomp_equiv_iff {G : SimpleGraph V} (ψ : T' ≃ T) {C : T ↪ V} :
    G.IsTriNonIsolated (ψ.toEmbedding.trans C) ↔ G.IsTriNonIsolated C := by
  refine ⟨fun ⟨C', hs⟩ ↦ ?_, fun ⟨C', hs⟩ ↦ ⟨_, (isTriSlideStep_precomp_equiv_iff ψ).mpr hs⟩⟩
  have hEq : C' = ψ.toEmbedding.trans (ψ.symm.toEmbedding.trans C') := by ext; simp
  exact ⟨_, (isTriSlideStep_precomp_equiv_iff ψ).mp (hEq ▸ hs)⟩

/-- Maximal connectivity is preserved by tile-label bijections. -/
theorem IsTriMaximallyConnected.of_tileEquiv {G : SimpleGraph V} (ψ : T ≃ T')
    (h : G.IsTriMaximallyConnected T) : G.IsTriMaximallyConnected T' := by
  obtain ⟨⟨C₀, hC₀⟩, hall⟩ := h
  refine ⟨⟨ψ.symm.toEmbedding.trans C₀, (isTriNonIsolated_precomp_equiv_iff ψ.symm).mpr hC₀⟩,
    fun C₁ C₂ hn₁ hn₂ ↦ ?_⟩
  have hEq : ∀ D : T' ↪ V, D = ψ.symm.toEmbedding.trans (ψ.toEmbedding.trans D) := fun D ↦ by
    ext; simp
  rw [hEq C₁] at hn₁; rw [hEq C₂] at hn₂; rw [hEq C₁, hEq C₂]
  exact (G.triSlideTileIso ψ).reachable_iff.mpr
    (hall _ _ ((isTriNonIsolated_precomp_equiv_iff ψ.symm).mp hn₁)
      ((isTriNonIsolated_precomp_equiv_iff ψ.symm).mp hn₂))

/-- Maximal connectivity criterion via hole-transitivity to `Set.range C₀` and full permutation
reachability at `C₀`. -/
theorem isTriMaximallyConnected_of_holeTransitive_and_perm {G : SimpleGraph V} (C₀ : T ↪ V)
    (h₀ : G.IsTriNonIsolated C₀)
    (hhole : ∀ C : T ↪ V, G.IsTriNonIsolated C →
      ∃ C' : T ↪ V, G.TriSlideReachable C C' ∧ Set.range C' = Set.range C₀)
    (hperm : ∀ σ : Equiv.Perm T, G.TriSlideReachable C₀ (triPermAct σ C₀)) :
    G.IsTriMaximallyConnected T := by
  refine ⟨⟨C₀, h₀⟩, fun C₁ C₂ hn₁ hn₂ ↦ ?_⟩
  obtain ⟨C₁', hr₁, hrange₁⟩ := hhole C₁ hn₁; obtain ⟨C₂', hr₂, hrange₂⟩ := hhole C₂ hn₂
  have hto₀ : ∀ {C' : T ↪ V}, Set.range C' = Set.range C₀ → G.TriSlideReachable C' C₀ :=
    fun hrange ↦ (triPermAct_triPermBetween hrange.symm ▸ hperm (triPermBetween hrange.symm)).symm
  exact (hr₁.trans (hto₀ hrange₁)).trans (hr₂.trans (hto₀ hrange₂)).symm

/-- Finite-tile swap criterion for maximal connectivity. -/
theorem isTriMaximallyConnected_of_holeTransitive_and_swap {G : SimpleGraph V} [Finite T]
    [DecidableEq T] (C₀ : T ↪ V) (h₀ : G.IsTriNonIsolated C₀)
    (hhole : ∀ C : T ↪ V, G.IsTriNonIsolated C →
      ∃ C' : T ↪ V, G.TriSlideReachable C C' ∧ Set.range C' = Set.range C₀)
    (hswap : ∀ a b : T, G.TriSlideReachable C₀ (triPermAct (Equiv.swap a b) C₀)) :
    G.IsTriMaximallyConnected T := by
  refine isTriMaximallyConnected_of_holeTransitive_and_perm C₀ h₀ hhole fun σ ↦ ?_
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul τ a b _ ih =>
    rw [triPermAct_mul]
    exact (hswap a b).trans ((triSlideReachable_triPermAct_iff (Equiv.swap a b)).mpr ih)

private lemma exists_option_extend_nonIsolated {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : 3 ≤ Fintype.card V - Fintype.card T) {C : T ↪ V} (hC : G.IsTriNonIsolated C) :
    ∃ (v : V) (hv : v ∉ Set.range C), G.IsTriNonIsolated (C.optionElim v hv) := by
  classical
  obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hC
  let occ : Finset V := Finset.univ.image C ∪ {u, w}
  have hocc_card : occ.card ≤ Fintype.card T + 2 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_image_of_injective _ C.injective).le Finset.card_le_two)
  obtain ⟨v, _, hv_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (by omega : occ.card < Fintype.card V)
  have hv_range : v ∉ Set.range C := fun ⟨t, ht⟩ ↦
    hv_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩))
  have hvu : v ≠ u := fun hEq ↦ hv_not (Finset.mem_union_right _ (by simp [hEq]))
  have hvw : v ≠ w := fun hEq ↦ hv_not (Finset.mem_union_right _ (by simp [hEq]))
  refine ⟨v, hv_range,
    isTriNonIsolated_iff_exists_triangle.mpr ⟨some a, u, w, hau, haw, huw, ?_, ?_⟩⟩
  · rintro ⟨_ | t, ht⟩; exacts [hvu ht, hu ⟨t, ht⟩]
  · rintro ⟨_ | t, ht⟩; exacts [hvw ht, hw ⟨t, ht⟩]

/-- **Virtual-Tile Monotonicity (`Option`)**: maximal connectivity descends from `Option T` to
`T` when `[Nonempty T]` and at least `3` holes remain after placing `T`. -/
theorem IsTriMaximallyConnected.of_option {G : SimpleGraph V} [Fintype V] [Fintype T] [Nonempty T]
    (hcard : 3 ≤ Fintype.card V - Fintype.card T)
    (hopt : G.IsTriMaximallyConnected (Option T)) : G.IsTriMaximallyConnected T := by
  classical
  obtain ⟨⟨D₀, hD₀⟩, hall⟩ := hopt
  obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hD₀
  obtain ⟨t₀⟩ := ‹Nonempty T›
  let C₀ : T ↪ V := Function.Embedding.some.trans (triPermAct (Equiv.swap a (some t₀)) D₀)
  have hC₀ : G.IsTriNonIsolated C₀ :=
    isTriNonIsolated_iff_exists_triangle.mpr ⟨t₀, u, w, by simpa [C₀] using hau,
      by simpa [C₀] using haw, huw, fun ⟨t, ht⟩ ↦ hu ⟨_, ht⟩, fun ⟨t, ht⟩ ↦ hw ⟨_, ht⟩⟩
  refine ⟨⟨C₀, hC₀⟩, fun C₁ C₂ hn₁ hn₂ ↦ ?_⟩
  obtain ⟨v₁, hv₁, hD₁⟩ := exists_option_extend_nonIsolated hcard hn₁
  obtain ⟨v₂, hv₂, hD₂⟩ := exists_option_extend_nonIsolated hcard hn₂
  have hres := (hall _ _ hD₁ hD₂).precomp_embedding (Function.Embedding.some : T ↪ Option T)
  have hEq₁ : Function.Embedding.some.trans (C₁.optionElim v₁ hv₁) = C₁ := by ext t; simp
  have hEq₂ : Function.Embedding.some.trans (C₂.optionElim v₂ hv₂) = C₂ := by ext t; simp
  rwa [hEq₁, hEq₂] at hres

private lemma isTriMaximallyConnected_fin_of_le {G : SimpleGraph V} [Fintype V] :
    ∀ {n m : ℕ}, 0 < n → n ≤ m → 2 ≤ Fintype.card V - m →
      G.IsTriMaximallyConnected (Fin m) → G.IsTriMaximallyConnected (Fin n)
  | _, 0, hn, hnm, _, _ => by omega
  | n, m + 1, hn, hnm, hcard, hm => by
    by_cases heq : n = m + 1
    · rwa [heq]
    · have hnm' : n ≤ m := by omega
      have hne : Nonempty (Fin m) := ⟨⟨0, lt_of_lt_of_le hn hnm'⟩⟩
      have hcard_opt : 3 ≤ Fintype.card V - Fintype.card (Fin m) := by
        rw [Fintype.card_fin]; omega
      exact isTriMaximallyConnected_fin_of_le hn hnm' (by omega)
        (IsTriMaximallyConnected.of_option hcard_opt (hm.of_tileEquiv (finSuccEquiv m)))

/-- **General Virtual-Tile Monotonicity**: maximal connectivity descends from `T₂` to any
nonempty tile type `T₁` of size at most `Fintype.card T₂` when `2 ≤ |V| - |T₂|`. -/
theorem IsTriMaximallyConnected.of_card_le {G : SimpleGraph V} [Fintype V] [Fintype T₁]
    [Fintype T₂] [Nonempty T₁] (hle : Fintype.card T₁ ≤ Fintype.card T₂)
    (hcard : 2 ≤ Fintype.card V - Fintype.card T₂)
    (h : G.IsTriMaximallyConnected T₂) : G.IsTriMaximallyConnected T₁ :=
  (isTriMaximallyConnected_fin_of_le Fintype.card_pos hle hcard
    (h.of_tileEquiv (Fintype.equivFin T₂))).of_tileEquiv (Fintype.equivFin T₁).symm
end MaximalConnectivity

/-! ### 6. Component Isomorphism, Counting Trick, and BFS God's Number Bounds -/

section CountingAndGodsNumber
variable {V T : Type*}
/-- Graph isomorphism between induced subgraphs of two connected components containing
configurations with identical occupied sets, preserving `Set.range`. -/
noncomputable def triComponentIsoOfSameRange {G : SimpleGraph V} {T : Type*}
    {S₁ S₂ : (G.triSlidePuzzleGraph T).ConnectedComponent} {C₁ C₂ : T ↪ V}
    (hC₁ : C₁ ∈ S₁.supp) (hC₂ : C₂ ∈ S₂.supp) (hrange : Set.range C₁ = Set.range C₂) :
    (G.triSlidePuzzleGraph T).induce S₁.supp ≃g (G.triSlidePuzzleGraph T).induce S₂.supp :=
  (G.triPermIso (triPermBetween hrange)).induce (by
    have hact : G.triPermIso (triPermBetween hrange) C₁ = C₂ := triPermAct_triPermBetween hrange
    have hmem : G.triPermIso (triPermBetween hrange) C₁ ∈
        ((G.triPermIso (triPermBetween hrange)).connectedComponentEquiv S₁).supp :=
      ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hC₁
    rw [hact] at hmem
    have hcomp := ConnectedComponent.eq_of_common_vertex hmem hC₂
    refine ⟨fun D hD ↦ ?_, fun D₁ _ D₂ _ hEq ↦ (G.triPermIso _).injective hEq, fun D hD ↦ ?_⟩
    · rw [← hcomp]; exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hD
    · rw [← hcomp] at hD
      exact ⟨(G.triPermIso (triPermBetween hrange)).symm D,
        ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hD,
        (G.triPermIso (triPermBetween hrange)).apply_symm_apply D⟩)

lemma triComponentIsoOfSameRange_coe_apply {G : SimpleGraph V}
    {S₁ S₂ : (G.triSlidePuzzleGraph T).ConnectedComponent} {C₁ C₂ : T ↪ V}
    (hC₁ : C₁ ∈ S₁.supp) (hC₂ : C₂ ∈ S₂.supp) (hrange : Set.range C₁ = Set.range C₂)
    (D : S₁.supp) :
    (triComponentIsoOfSameRange hC₁ hC₂ hrange D).1 = triPermAct (triPermBetween hrange) D.1 := by
  unfold triComponentIsoOfSameRange; rfl

/-- `SimpleGraph.triComponentIsoOfSameRange` preserves `Set.range` on every configuration. -/
theorem range_triComponentIsoOfSameRange {G : SimpleGraph V}
    {S₁ S₂ : (G.triSlidePuzzleGraph T).ConnectedComponent} {C₁ C₂ : T ↪ V}
    (hC₁ : C₁ ∈ S₁.supp) (hC₂ : C₂ ∈ S₂.supp) (hrange : Set.range C₁ = Set.range C₂)
    (D : S₁.supp) :
    Set.range (triComponentIsoOfSameRange hC₁ hC₂ hrange D).1 = Set.range D.1 := by
  rw [triComponentIsoOfSameRange_coe_apply, range_triPermAct]

/-- Positivity of the number of home configurations in a component meeting `O₀`. -/
theorem triComponentHomeConfig_card_pos {G : SimpleGraph V} [Finite V]
    {O₀ : Finset V} {S₀ : (G.triSlidePuzzleGraph T).ConnectedComponent}
    (hmeet : ∃ C ∈ S₀.supp, Set.range C = (O₀ : Set V)) :
    0 < Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} := by
  obtain ⟨C₀, hC₀_mem, hC₀_range⟩ := hmeet
  have hne : Nonempty {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} :=
    ⟨⟨⟨C₀, hC₀_mem⟩, hC₀_range⟩⟩
  exact Nat.card_pos

/-- **Component Counting Trick (multiplicative form)**: if `O₀ : Finset V` is met by every
non-isolated component and `S₀ ∈ G.triNonIsolatedComponents T`, then
`Nat.card (G.triNonIsolatedComponents T) * m = Nat.factorial (Fintype.card T)`. -/
theorem card_triNonIsolatedComponents_mul_eq_factorial {G : SimpleGraph V} [Finite V] [Fintype T]
    {O₀ : Finset V}
    (hmeet : ∀ S ∈ G.triNonIsolatedComponents T, ∃ C ∈ S.supp, Set.range C = (O₀ : Set V))
    {S₀ : (G.triSlidePuzzleGraph T).ConnectedComponent} (hS₀ : S₀ ∈ G.triNonIsolatedComponents T) :
    Nat.card (G.triNonIsolatedComponents T) *
        Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} =
      Nat.factorial (Fintype.card T) := by
  classical
  cases nonempty_fintype (G.triNonIsolatedComponents T)
  obtain ⟨C₀, hC₀_mem, hC₀_range⟩ := hmeet S₀ hS₀
  have hC₀_non : G.IsTriNonIsolated C₀ :=
    mem_triNonIsolatedComponents_iff_forall.mp hS₀ C₀ hC₀_mem
  let Home := {C : T ↪ V // Set.range C = (O₀ : Set V)}
  let hHome_perm : Equiv.Perm T ≃ Home :=
    { toFun := fun σ ↦ ⟨triPermAct σ C₀, by rw [range_triPermAct, hC₀_range]⟩
      invFun := fun C ↦ triPermBetween (hC₀_range.trans C.2.symm)
      left_inv := fun _ ↦ (eq_triPermBetween_of_triPermAct_eq _ rfl).symm
      right_inv := fun C ↦ Subtype.ext (triPermAct_triPermBetween (hC₀_range.trans C.2.symm)) }
  let partEquiv : Home ≃
      Σ S : G.triNonIsolatedComponents T, {C : S.1.supp // Set.range C.1 = (O₀ : Set V)} :=
    { toFun := fun C ↦
        ⟨⟨(G.triSlidePuzzleGraph T).connectedComponentMk C.1,
          mk_mem_triNonIsolatedComponents_iff.mpr
            (isTriNonIsolated_of_range_eq (hC₀_range.trans C.2.symm) hC₀_non)⟩,
          ⟨⟨C.1, rfl⟩, C.2⟩⟩
      invFun := fun p ↦ ⟨p.2.1.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨S, hS⟩, ⟨⟨C, hC⟩, hrange⟩⟩; cases (hC : _ = S); rfl }
  have hfiber : ∀ S : G.triNonIsolatedComponents T,
      Nat.card {C : S.1.supp // Set.range C.1 = (O₀ : Set V)} =
        Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} := by
    intro ⟨S, hS⟩; obtain ⟨C_S, hCS_mem, hCS_range⟩ := hmeet S hS
    let φ := G.triComponentIsoOfSameRange hCS_mem hC₀_mem (hCS_range.trans hC₀_range.symm)
    refine Nat.card_congr
      { toFun := fun C ↦ ⟨φ C.1, (range_triComponentIsoOfSameRange hCS_mem hC₀_mem _ C.1).trans C.2⟩
        invFun := fun C ↦ ⟨φ.symm C.1, by
          have hrg := range_triComponentIsoOfSameRange hCS_mem hC₀_mem
            (hCS_range.trans hC₀_range.symm) (φ.symm C.1)
          rw [φ.apply_symm_apply] at hrg; exact hrg.symm.trans C.2⟩
        left_inv := fun C ↦ Subtype.ext (φ.symm_apply_apply C.1)
        right_inv := fun C ↦ Subtype.ext (φ.apply_symm_apply C.1) }
  calc Nat.card (G.triNonIsolatedComponents T) *
        Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)}
    _ = ∑ _ : G.triNonIsolatedComponents T,
        Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} := by
      simp [Finset.sum_const, Nat.card_eq_fintype_card]
    _ = Nat.card Home := by rw [Nat.card_congr partEquiv, Nat.card_sigma]; simp [hfiber]
    _ = Nat.factorial (Fintype.card T) := by
      rw [← Nat.card_congr hHome_perm, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- **Component Counting Trick (guarded division form)**: under the hypotheses of
`SimpleGraph.card_triNonIsolatedComponents_mul_eq_factorial`, the number of non-isolated
components equals `Nat.factorial (Fintype.card T) / m`. -/
theorem card_triNonIsolatedComponents_eq_factorial_div {G : SimpleGraph V} [Finite V] [Fintype T]
    {O₀ : Finset V}
    (hmeet : ∀ S ∈ G.triNonIsolatedComponents T, ∃ C ∈ S.supp, Set.range C = (O₀ : Set V))
    {S₀ : (G.triSlidePuzzleGraph T).ConnectedComponent} (hS₀ : S₀ ∈ G.triNonIsolatedComponents T) :
    Nat.card (G.triNonIsolatedComponents T) = Nat.factorial (Fintype.card T) /
      Nat.card {C : S₀.supp // Set.range C.1 = (O₀ : Set V)} :=
  Nat.eq_div_of_mul_eq_left (triComponentHomeConfig_card_pos (hmeet S₀ hS₀)).ne'
    (card_triNonIsolatedComponents_mul_eq_factorial hmeet hS₀)

/-- Diameter of a connected component `S` of `G.triSlidePuzzleGraph T`. -/
noncomputable def triComponentDiameter (G : SimpleGraph V) (T : Type*)
    (S : (G.triSlidePuzzleGraph T).ConnectedComponent) : ℕ :=
  sSup {k : ℕ | ∃ C₁ ∈ S.supp, ∃ C₂ ∈ S.supp, (G.triSlidePuzzleGraph T).dist C₁ C₂ = k}

lemma triComponentDiameter_def (G : SimpleGraph V) (T : Type*)
    (S : (G.triSlidePuzzleGraph T).ConnectedComponent) :
    G.triComponentDiameter T S =
      sSup {k : ℕ | ∃ C₁ ∈ S.supp, ∃ C₂ ∈ S.supp, (G.triSlidePuzzleGraph T).dist C₁ C₂ = k} := by
  unfold triComponentDiameter; rfl

/-- God's number of the triangular-slide puzzle on `G` with tile type `T`. -/
noncomputable def triGodsNumber (G : SimpleGraph V) (T : Type*) : ℕ :=
  sSup {k : ℕ | ∃ C₁ C₂ : T ↪ V, G.TriSlideReachable C₁ C₂ ∧
    (G.triSlidePuzzleGraph T).dist C₁ C₂ = k}

lemma triGodsNumber_def (G : SimpleGraph V) (T : Type*) :
    G.triGodsNumber T = sSup {k : ℕ | ∃ C₁ C₂ : T ↪ V, G.TriSlideReachable C₁ C₂ ∧
      (G.triSlidePuzzleGraph T).dist C₁ C₂ = k} := by
  unfold triGodsNumber; rfl

/-- BFS depth of `C₀ : T ↪ V` in its connected component of `G.triSlidePuzzleGraph T`. -/
noncomputable def triBfsDepth (G : SimpleGraph V) {T : Type*} (C₀ : T ↪ V) : ℕ :=
  sSup {k : ℕ | ∃ C' ∈ ((G.triSlidePuzzleGraph T).connectedComponentMk C₀).supp,
    (G.triSlidePuzzleGraph T).dist C₀ C' = k}

lemma triBfsDepth_def (G : SimpleGraph V) (C₀ : T ↪ V) :
    G.triBfsDepth C₀ =
      sSup {k : ℕ | ∃ C' ∈ ((G.triSlidePuzzleGraph T).connectedComponentMk C₀).supp,
        (G.triSlidePuzzleGraph T).dist C₀ C' = k} := by
  unfold triBfsDepth; rfl

private lemma bddAbove_dist_range (G : SimpleGraph V) (T : Type*) [Finite V] :
    BddAbove (Set.range fun p : (T ↪ V) × (T ↪ V) ↦ (G.triSlidePuzzleGraph T).dist p.1 p.2) := by
  classical
  by_cases hne : Nonempty (T ↪ V)
  · obtain ⟨C⟩ := hne
    have : Finite T := Finite.of_injective C C.injective
    exact (Set.finite_range _).bddAbove
  · have : IsEmpty ((T ↪ V) × (T ↪ V)) := ⟨fun p ↦ hne ⟨p.1⟩⟩
    exact (Set.finite_range _).bddAbove

/-- Any two configurations in `S.supp` have distance at most `G.triComponentDiameter T S`. -/
theorem dist_le_triComponentDiameter {G : SimpleGraph V} [Finite V]
    {S : (G.triSlidePuzzleGraph T).ConnectedComponent} {C₁ C₂ : T ↪ V}
    (h₁ : C₁ ∈ S.supp) (h₂ : C₂ ∈ S.supp) :
    (G.triSlidePuzzleGraph T).dist C₁ C₂ ≤ G.triComponentDiameter T S :=
  le_csSup ((bddAbove_dist_range G T).mono (by rintro _ ⟨D₁, _, D₂, _, rfl⟩; exact ⟨(D₁, D₂), rfl⟩))
    ⟨C₁, h₁, C₂, h₂, rfl⟩

/-- Upper bound criterion for `SimpleGraph.triComponentDiameter`. -/
theorem triComponentDiameter_le {G : SimpleGraph V}
    {S : (G.triSlidePuzzleGraph T).ConnectedComponent} {b : ℕ}
    (hb : ∀ C₁ ∈ S.supp, ∀ C₂ ∈ S.supp, (G.triSlidePuzzleGraph T).dist C₁ C₂ ≤ b) :
    G.triComponentDiameter T S ≤ b := by
  refine csSup_le ?_ fun _ ⟨C₁, h₁, C₂, h₂, hk⟩ ↦ hk ▸ hb C₁ h₁ C₂ h₂
  obtain ⟨C, hC⟩ := S.nonempty_supp; exact ⟨0, C, hC, C, hC, SimpleGraph.dist_self⟩

/-- Any reachable pair of configurations has distance at most `G.triGodsNumber T`. -/
theorem dist_le_triGodsNumber {G : SimpleGraph V} [Finite V] {C₁ C₂ : T ↪ V}
    (h : G.TriSlideReachable C₁ C₂) :
    (G.triSlidePuzzleGraph T).dist C₁ C₂ ≤ G.triGodsNumber T :=
  le_csSup ((bddAbove_dist_range G T).mono (by rintro _ ⟨D₁, D₂, _, rfl⟩; exact ⟨(D₁, D₂), rfl⟩))
    ⟨C₁, C₂, h, rfl⟩

/-- Upper bound criterion for `SimpleGraph.triGodsNumber` (guarded by `[Nonempty (T ↪ V)]`). -/
theorem triGodsNumber_le {G : SimpleGraph V} [Nonempty (T ↪ V)] {b : ℕ}
    (hb : ∀ C₁ C₂ : T ↪ V, G.TriSlideReachable C₁ C₂ →
      (G.triSlidePuzzleGraph T).dist C₁ C₂ ≤ b) : G.triGodsNumber T ≤ b := by
  refine csSup_le ?_ fun _ ⟨C₁, C₂, hr, hk⟩ ↦ hk ▸ hb C₁ C₂ hr
  obtain ⟨C⟩ := ‹Nonempty (T ↪ V)›; exact ⟨0, C, C, TriSlideReachable.refl C, SimpleGraph.dist_self⟩

/-- Every component diameter is at most `G.triGodsNumber T`. -/
theorem triComponentDiameter_le_triGodsNumber {G : SimpleGraph V} [Finite V]
    (S : (G.triSlidePuzzleGraph T).ConnectedComponent) :
    G.triComponentDiameter T S ≤ G.triGodsNumber T :=
  triComponentDiameter_le fun _ h₁ _ h₂ ↦ dist_le_triGodsNumber (S.reachable_of_mem_supp h₁ h₂)

private lemma walk_to_induce_supp {H : SimpleGraph (T ↪ V)} {S : H.ConnectedComponent}
    {C₁ C₂ : T ↪ V} (h₁ : C₁ ∈ S.supp) : ∀ p : H.Walk C₁ C₂,
    ∃ (h₂ : C₂ ∈ S.supp) (q : (H.induce S.supp).Walk ⟨C₁, h₁⟩ ⟨C₂, h₂⟩), q.length = p.length
  | .nil => ⟨h₁, .nil, rfl⟩
  | .cons hadj p => by
    have hmid : _ ∈ S.supp := S.mem_supp_of_adj_mem_supp h₁ hadj
    obtain ⟨h₂, q, hlen⟩ := walk_to_induce_supp hmid p
    have hadj' : (H.induce S.supp).Adj ⟨C₁, h₁⟩ ⟨_, hmid⟩ := hadj
    exact ⟨h₂, .cons hadj' q, by simp [Walk.length_cons, hlen]⟩

private lemma induce_supp_dist_eq {H : SimpleGraph (T ↪ V)}
    {S : H.ConnectedComponent} {C₁ C₂ : T ↪ V} (h₁ : C₁ ∈ S.supp) (h₂ : C₂ ∈ S.supp) :
    (H.induce S.supp).dist ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ = H.dist C₁ C₂ := by
  refine le_antisymm ?_ (Hom.dist_le S.toSimpleGraph_hom (S.reachable_toSimpleGraph h₁ h₂))
  obtain ⟨p, hp⟩ := (S.reachable_of_mem_supp h₁ h₂).exists_walk_length_eq_dist
  obtain ⟨_, q, hlen⟩ := walk_to_induce_supp h₁ p; exact (dist_le q).trans_eq (hlen.trans hp)

/-- Isomorphic connected components have equal diameters. -/
theorem triComponentDiameter_eq_of_iso {G : SimpleGraph V} [Finite V]
    {S₁ S₂ : (G.triSlidePuzzleGraph T).ConnectedComponent}
    (φ : (G.triSlidePuzzleGraph T).induce S₁.supp ≃g
      (G.triSlidePuzzleGraph T).induce S₂.supp) :
    G.triComponentDiameter T S₁ = G.triComponentDiameter T S₂ := by
  refine le_antisymm (triComponentDiameter_le fun C₁ h₁ C₂ h₂ ↦ ?_)
    (triComponentDiameter_le fun C₁ h₁ C₂ h₂ ↦ ?_)
  · rw [← induce_supp_dist_eq h₁ h₂, ← φ.dist_eq ⟨C₁, h₁⟩ ⟨C₂, h₂⟩,
      induce_supp_dist_eq (φ ⟨C₁, h₁⟩).2 (φ ⟨C₂, h₂⟩).2]
    exact dist_le_triComponentDiameter (φ ⟨C₁, h₁⟩).2 (φ ⟨C₂, h₂⟩).2
  · rw [← induce_supp_dist_eq h₁ h₂, ← φ.symm.dist_eq ⟨C₁, h₁⟩ ⟨C₂, h₂⟩,
      induce_supp_dist_eq (φ.symm ⟨C₁, h₁⟩).2 (φ.symm ⟨C₂, h₂⟩).2]
    exact dist_le_triComponentDiameter (φ.symm ⟨C₁, h₁⟩).2 (φ.symm ⟨C₂, h₂⟩).2

/-- `triGodsNumber G T` equals the supremum of `triComponentDiameter G T S`. -/
theorem triGodsNumber_eq_sSup_triComponentDiameter (G : SimpleGraph V) [Finite V]
    [Nonempty (T ↪ V)] :
    G.triGodsNumber T = sSup {k : ℕ | ∃ S : (G.triSlidePuzzleGraph T).ConnectedComponent,
      G.triComponentDiameter T S = k} := by
  refine le_antisymm (triGodsNumber_le fun C₁ C₂ hr ↦ ?_) (csSup_le ?_ fun _ ⟨S, h⟩ ↦
    h ▸ triComponentDiameter_le_triGodsNumber S)
  · let S := (G.triSlidePuzzleGraph T).connectedComponentMk C₁
    refine (dist_le_triComponentDiameter (rfl : C₁ ∈ S.supp)
      (ConnectedComponent.sound hr.symm)).trans (le_csSup ((bddAbove_dist_range G T).mono ?_)
        ⟨S, rfl⟩)
    rintro k ⟨S', rfl⟩; obtain ⟨C', hC'⟩ := S'.nonempty_supp
    obtain ⟨D₁, _, D₂, _, hdist⟩ := Nat.sSup_mem
      (⟨0, C', hC', C', hC', SimpleGraph.dist_self⟩ :
        {m : ℕ | ∃ D₁ ∈ S'.supp, ∃ D₂ ∈ S'.supp, (G.triSlidePuzzleGraph T).dist D₁ D₂ = m}.Nonempty)
      ((bddAbove_dist_range G T).mono (by rintro _ ⟨D₁, _, D₂, _, rfl⟩; exact ⟨(D₁, D₂), rfl⟩))
    exact ⟨(D₁, D₂), hdist⟩
  · obtain ⟨C⟩ := ‹Nonempty (T ↪ V)›
    exact ⟨G.triComponentDiameter T ((G.triSlidePuzzleGraph T).connectedComponentMk C), _, rfl⟩

/-- Under `[Nonempty (T ↪ V)]`, God's number is attained by a reachable pair. -/
theorem exists_dist_eq_triGodsNumber (G : SimpleGraph V) [Finite V]
    [Nonempty (T ↪ V)] :
    ∃ C₁ C₂ : T ↪ V, G.TriSlideReachable C₁ C₂ ∧
      (G.triSlidePuzzleGraph T).dist C₁ C₂ = G.triGodsNumber T := by
  obtain ⟨C⟩ := ‹Nonempty (T ↪ V)›
  exact Nat.sSup_mem
    (⟨0, C, C, TriSlideReachable.refl C, SimpleGraph.dist_self⟩ :
      {k : ℕ | ∃ C₁ C₂ : T ↪ V, G.TriSlideReachable C₁ C₂ ∧
        (G.triSlidePuzzleGraph T).dist C₁ C₂ = k}.Nonempty)
    ((bddAbove_dist_range G T).mono (by rintro _ ⟨D₁, D₂, _, rfl⟩; exact ⟨(D₁, D₂), rfl⟩))

/-- Any configuration in the component of `C₀` has distance at most `G.triBfsDepth C₀`. -/
theorem dist_le_triBfsDepth {G : SimpleGraph V} [Finite V] {C₀ C' : T ↪ V}
    (h : C' ∈ ((G.triSlidePuzzleGraph T).connectedComponentMk C₀).supp) :
    (G.triSlidePuzzleGraph T).dist C₀ C' ≤ G.triBfsDepth C₀ :=
  le_csSup ((bddAbove_dist_range G T).mono (by rintro _ ⟨D, _, rfl⟩; exact ⟨(C₀, D), rfl⟩))
    ⟨C', h, rfl⟩

/-- **BFS Lower Bound on Component Diameter**: `d ≤ diam(⟦C₀⟧)`. -/
theorem triBfsDepth_le_triComponentDiameter {G : SimpleGraph V} [Finite V]
    (C₀ : T ↪ V) : G.triBfsDepth C₀ ≤
      G.triComponentDiameter T ((G.triSlidePuzzleGraph T).connectedComponentMk C₀) :=
  csSup_le ⟨0, C₀, rfl, SimpleGraph.dist_self⟩ fun _ ⟨_, hC', hk⟩ ↦
    hk ▸ dist_le_triComponentDiameter rfl hC'

/-- **BFS Upper Bound on Component Diameter**: `diam(⟦C₀⟧) ≤ 2 * d`. -/
theorem triComponentDiameter_le_two_mul_triBfsDepth {G : SimpleGraph V} [Finite V]
    (C₀ : T ↪ V) :
    G.triComponentDiameter T ((G.triSlidePuzzleGraph T).connectedComponentMk C₀) ≤
      2 * G.triBfsDepth C₀ := by
  refine triComponentDiameter_le fun C₁ h₁ C₂ h₂ ↦ ?_
  have htri := (ConnectedComponent.exact h₁).dist_triangle_left C₂
  have hd₁ : (G.triSlidePuzzleGraph T).dist C₁ C₀ ≤ G.triBfsDepth C₀ := by
    rw [dist_comm]; exact dist_le_triBfsDepth h₁
  have hd₂ : (G.triSlidePuzzleGraph T).dist C₀ C₂ ≤ G.triBfsDepth C₀ := dist_le_triBfsDepth h₂
  omega

/-- **BFS Lower Bound on God's Number**: `d ≤ triGodsNumber G T`. -/
theorem triBfsDepth_le_triGodsNumber {G : SimpleGraph V} [Finite V] (C₀ : T ↪ V) :
    G.triBfsDepth C₀ ≤ G.triGodsNumber T :=
  (triBfsDepth_le_triComponentDiameter C₀).trans (triComponentDiameter_le_triGodsNumber _)

/-- **BFS Upper Bound on God's Number (component-isomorphism form)**: if every non-isolated
component is isomorphic to `⟦C₀⟧`, then `triGodsNumber G T ≤ 2 * G.triBfsDepth C₀`. -/
theorem triGodsNumber_le_two_mul_triBfsDepth_of_iso {G : SimpleGraph V} [Finite V]
    (C₀ : T ↪ V) (hiso : ∀ S ∈ G.triNonIsolatedComponents T,
      Nonempty ((G.triSlidePuzzleGraph T).induce S.supp ≃g (G.triSlidePuzzleGraph T).induce
        ((G.triSlidePuzzleGraph T).connectedComponentMk C₀).supp)) :
    G.triGodsNumber T ≤ 2 * G.triBfsDepth C₀ := by
  have hne : Nonempty (T ↪ V) := ⟨C₀⟩
  refine triGodsNumber_le fun C₁ C₂ hr ↦ ?_
  let S := (G.triSlidePuzzleGraph T).connectedComponentMk C₁
  by_cases hS : S ∈ G.triNonIsolatedComponents T
  · obtain ⟨φ⟩ := hiso S hS
    exact ((dist_le_triComponentDiameter (rfl : C₁ ∈ S.supp)
        (ConnectedComponent.sound hr.symm)).trans_eq
      (triComponentDiameter_eq_of_iso φ)).trans (triComponentDiameter_le_two_mul_triBfsDepth C₀)
  · have hisoC₁ : ¬ G.IsTriNonIsolated C₁ := fun h ↦ hS (mk_mem_triNonIsolatedComponents_iff.mpr h)
    obtain ⟨p⟩ := hr
    cases p with | nil => simp | cons hadj _ => exact (hisoC₁ ⟨_, hadj⟩).elim

/-- **BFS Upper Bound on God's Number (range-meeting form)**: if every non-isolated component
contains a configuration with occupied set `Set.range C₀`, then
`triGodsNumber G T ≤ 2 * G.triBfsDepth C₀`. -/
theorem triGodsNumber_le_two_mul_triBfsDepth_of_meet_range {G : SimpleGraph V} [Finite V]
    (C₀ : T ↪ V)
    (hmeet : ∀ S ∈ G.triNonIsolatedComponents T, ∃ C ∈ S.supp, Set.range C = Set.range C₀) :
    G.triGodsNumber T ≤ 2 * G.triBfsDepth C₀ :=
  triGodsNumber_le_two_mul_triBfsDepth_of_iso C₀ fun S hS ↦
    let ⟨_, hC, hrange⟩ := hmeet S hS
    ⟨G.triComponentIsoOfSameRange hC rfl hrange⟩
end CountingAndGodsNumber

end SimpleGraph
