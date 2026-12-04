module

public import PaperLib.Combinatorics.SlidingPuzzle.TriangularSlide

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Tight Corners and Trimmed-Board Component Counting

Reusable tight-corner invariance, excursion elimination, and trimmed-board component counting
for two-hole triangular-slide puzzles on arbitrary simple graphs `G : SimpleGraph V`.

## Main declarations

- `SimpleGraph.IsTightCorner`, `SimpleGraph.tightCornerSet`, `SimpleGraph.trimmedGraph`,
  `SimpleGraph.trimmedGraphIso`, `SimpleGraph.tightCorners`, `SimpleGraph.trimmedFinset`,
  `SimpleGraph.isTightCorner_iff_degree_two`, `SimpleGraph.IsTightCorner.eq_or_eq_of_adj`,
  `SimpleGraph.IsTightCorner.exists_unique_triangle`, `SimpleGraph.IsTightCorner.of_iso`
- `SimpleGraph.IsTightCorner.reachable_invariant`,
  `SimpleGraph.IsTightCorner.reachable_invariant_detail`,
  `SimpleGraph.IsTightCorner.reachable_eq_or_notMem_range`,
  `SimpleGraph.IsTriSlideStepChain`,
  `SimpleGraph.triSlideReachable_iff_exists_isTriSlideStepChain`,
  `SimpleGraph.tightCorner_mem_iff_of_triSlideReachable`,
  `SimpleGraph.TriSlideReachable.trimmedGraph`
- `SimpleGraph.triNonIsolatedComponentsEquivTrimmedSigma`,
  `SimpleGraph.triNonIsolatedComponentsEquivTrimmed`,
  `SimpleGraph.triNonIsolatedComponentsEquivTrimmedFin`,
  `SimpleGraph.card_triNonIsolatedComponents_eq_of_tightCorners`,
  `SimpleGraph.card_triNonIsolatedComponents_eq_of_tightCorners_card`,
  `SimpleGraph.card_triNonIsolatedComponents_eq_of_tightCorners_fin`
-/

public section

namespace SimpleGraph

/-! ### 1. Tight Corners and Trimmed Graphs -/

section TightCorners

variable {V W : Type*}

/-- A vertex `v` is a tight corner of `G` if its neighborhood consists of two distinct adjacent
vertices `{a, b}` (so `v` has degree `2` and lies in a unique triangle `{v, a, b}`). -/
def IsTightCorner (G : SimpleGraph V) (v : V) : Prop :=
  ∃ a b : V, a ≠ b ∧ G.neighborSet v = {a, b} ∧ G.Adj a b

lemma isTightCorner_def (G : SimpleGraph V) (v : V) :
    G.IsTightCorner v = (∃ a b : V, a ≠ b ∧ G.neighborSet v = {a, b} ∧ G.Adj a b) := by
  unfold IsTightCorner; rfl

lemma isTightCorner_iff {G : SimpleGraph V} {v : V} :
    G.IsTightCorner v ↔ ∃ a b : V, a ≠ b ∧ G.neighborSet v = {a, b} ∧ G.Adj a b := by
  unfold IsTightCorner; rfl

/-- Any neighbor of a tight corner `v` equals one of two distinct neighbors `u₁ ≠ u₂` of `v`. -/
theorem IsTightCorner.eq_or_eq_of_adj {G : SimpleGraph V} {v u₁ u₂ w : V}
    (hv : G.IsTightCorner v) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂)
    (hw : G.Adj v w) : w = u₁ ∨ w = u₂ := by
  obtain ⟨a, b, _, hns, _⟩ := hv
  have ha₁ : u₁ ∈ G.neighborSet v := hu₁
  have ha₂ : u₂ ∈ G.neighborSet v := hu₂
  have haw : w ∈ G.neighborSet v := hw
  rw [hns] at ha₁ ha₂ haw
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with h₂ | h₂
  · exact (hne h₂.symm).elim
  · subst h₂
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using haw
  · subst h₂
    rcases haw with rfl | rfl <;> simp
  · exact (hne h₂.symm).elim

/-- The neighbor set of a tight corner `v` equals `{u₁, u₂}` for any two distinct neighbors
`u₁ ≠ u₂` of `v`. -/
theorem IsTightCorner.neighborSet_eq_of_adj_ne {G : SimpleGraph V} {v u₁ u₂ : V}
    (hv : G.IsTightCorner v) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    G.neighborSet v = {u₁, u₂} := by
  ext w
  rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨hv.eq_or_eq_of_adj hu₁ hu₂ hne, fun hw ↦ hw.elim (fun h ↦ h ▸ hu₁) (fun h ↦ h ▸ hu₂)⟩

/-- Any two distinct neighbors of a tight corner `v` are adjacent in `G`. -/
theorem IsTightCorner.adj_of_adj_ne {G : SimpleGraph V} {v u₁ u₂ : V}
    (hv : G.IsTightCorner v) (hu₁ : G.Adj v u₁) (hu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    G.Adj u₁ u₂ := by
  obtain ⟨a, b, _, hns, hadj⟩ := hv
  have ha₁ : u₁ ∈ G.neighborSet v := hu₁
  have ha₂ : u₂ ∈ G.neighborSet v := hu₂
  rw [hns] at ha₁ ha₂
  rcases ha₁ with rfl | rfl <;> rcases ha₂ with h₂ | h₂
  · exact (hne h₂.symm).elim
  · exact h₂ ▸ hadj
  · exact h₂ ▸ hadj.symm
  · exact (hne h₂.symm).elim

/-- A tight corner `v` lies in a unique triangle `{v, a, b}` of `G`. -/
theorem IsTightCorner.exists_unique_triangle {G : SimpleGraph V} {v : V}
    (hv : G.IsTightCorner v) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧
      ∀ x y : V, G.Adj v x → G.Adj v y → G.Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨a, b, hab, hns, hadj⟩ := hv
  have hva : G.Adj v a := (mem_neighborSet G v a).mp (hns ▸ Set.mem_insert a {b})
  have hvb : G.Adj v b := (mem_neighborSet G v b).mp (hns ▸ Set.mem_insert_of_mem a rfl)
  refine ⟨a, b, hab, hva, hvb, hadj, fun x y hx hy hxy ↦ ?_⟩
  have hx' : x ∈ G.neighborSet v := hx
  have hy' : y ∈ G.neighborSet v := hy
  rw [hns] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact (hxy.ne rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (hxy.ne rfl).elim

/-- Graph isomorphisms preserve tight corners. -/
theorem IsTightCorner.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {v : V}
    (hv : G.IsTightCorner v) : H.IsTightCorner (φ v) := by
  obtain ⟨a, b, hab, hns, hadj⟩ := hv
  refine ⟨φ a, φ b, fun h ↦ hab (φ.injective h), ?_, φ.map_adj_iff.mpr hadj⟩
  ext w
  rw [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hw
    have hw' : φ.symm w ∈ G.neighborSet v := by
      rw [mem_neighborSet]
      exact φ.map_adj_iff.mp (by simpa using hw)
    rw [hns] at hw'
    rcases hw' with h1 | h2
    · exact Or.inl (φ.symm_apply_eq.mp h1)
    · exact Or.inr (φ.symm_apply_eq.mp h2)
  · rintro (rfl | rfl)
    · exact φ.map_adj_iff.mpr ((mem_neighborSet G v a).mp (hns ▸ Set.mem_insert a {b}))
    · exact φ.map_adj_iff.mpr ((mem_neighborSet G v b).mp (hns ▸ Set.mem_insert_of_mem a rfl))

/-- Graph isomorphisms preserve and reflect tight corners. -/
theorem Iso.isTightCorner_iff {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) {v : V} :
    H.IsTightCorner (φ v) ↔ G.IsTightCorner v :=
  ⟨fun h ↦ by simpa using h.of_iso φ.symm, fun h ↦ h.of_iso φ⟩

/-- Finite-graph characterization of `SimpleGraph.IsTightCorner` via degree `2` and
`neighborFinset`. -/
theorem isTightCorner_iff_degree_two {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} :
    G.IsTightCorner v ↔
      G.degree v = 2 ∧ ∃ a b : V, a ≠ b ∧ G.neighborFinset v = {a, b} ∧ G.Adj a b := by
  constructor
  · rintro ⟨a, b, hab, hns, hadj⟩
    have hfin : G.neighborFinset v = {a, b} := by
      ext w
      rw [mem_neighborFinset, ← mem_neighborSet, hns]
      simp
    refine ⟨?_, a, b, hab, hfin, hadj⟩
    rw [← card_neighborFinset_eq_degree, hfin, Finset.card_pair hab]
  · rintro ⟨_, a, b, hab, hfin, hadj⟩
    refine ⟨a, b, hab, ?_, hadj⟩
    ext w
    rw [mem_neighborSet, ← mem_neighborFinset, hfin]
    simp

/-- Any tight corner in a finite graph has degree `2`. -/
theorem IsTightCorner.degree_eq_two {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {v : V} (hv : G.IsTightCorner v) : G.degree v = 2 := by
  classical
  exact (isTightCorner_iff_degree_two.mp hv).1

/-- Decidability of `SimpleGraph.IsTightCorner` on finite graphs with decidable equality and
adjacency. -/
instance instDecidablePredIsTightCorner (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : DecidablePred G.IsTightCorner :=
  fun v ↦ decidable_of_iff
    (G.degree v = 2 ∧ ∃ a b : V, a ≠ b ∧ G.neighborFinset v = {a, b} ∧ G.Adj a b)
    isTightCorner_iff_degree_two.symm

/-- The set of tight-corner vertices of `G`. -/
def tightCornerSet (G : SimpleGraph V) : Set V := {v | G.IsTightCorner v}

lemma tightCornerSet_def (G : SimpleGraph V) :
    G.tightCornerSet = {v | G.IsTightCorner v} := by
  unfold tightCornerSet; rfl

@[simp, grind =]
lemma mem_tightCornerSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.tightCornerSet ↔ G.IsTightCorner v := by
  unfold tightCornerSet; rfl

/-- The trimmed graph obtained by deleting all tight corners from `G`. -/
def trimmedGraph (G : SimpleGraph V) : SimpleGraph {v : V // ¬ G.IsTightCorner v} :=
  G.induce {v : V | ¬ G.IsTightCorner v}

lemma trimmedGraph_def (G : SimpleGraph V) :
    G.trimmedGraph = G.induce {v : V | ¬ G.IsTightCorner v} := by
  unfold trimmedGraph; rfl

@[simp, grind =]
lemma trimmedGraph_adj {G : SimpleGraph V} {u v : {v : V // ¬ G.IsTightCorner v}} :
    G.trimmedGraph.Adj u v ↔ G.Adj u.1 v.1 := by
  unfold trimmedGraph; rfl

/-- Graph isomorphisms restrict to isomorphisms between trimmed graphs. -/
def trimmedGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    G.trimmedGraph ≃g H.trimmedGraph where
  toFun v := ⟨φ v.1, fun h ↦ v.2 ((Iso.isTightCorner_iff φ).mp h)⟩
  invFun w := ⟨φ.symm w.1, fun h ↦ w.2 ((Iso.isTightCorner_iff φ.symm).mp h)⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.1)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.1)
  map_rel_iff' := by
    intro u v
    simp [trimmedGraph_adj, φ.map_adj_iff]

@[simp, grind =]
lemma trimmedGraphIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (v : {v : V // ¬ G.IsTightCorner v}) :
    (trimmedGraphIso φ v).1 = φ v.1 := by
  unfold trimmedGraphIso; rfl

@[simp, grind =]
lemma trimmedGraphIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (w : {w : W // ¬ H.IsTightCorner w}) :
    ((trimmedGraphIso φ).symm w).1 = φ.symm w.1 := by
  unfold trimmedGraphIso; rfl

/-- The finset of tight-corner vertices of a finite graph `G`. -/
def tightCorners (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter G.IsTightCorner

lemma tightCorners_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.tightCorners = Finset.univ.filter G.IsTightCorner := by
  unfold tightCorners; rfl

@[simp, grind =]
lemma mem_tightCorners {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v : V} : v ∈ G.tightCorners ↔ G.IsTightCorner v := by
  simp [tightCorners_def]

/-- The finset of non-tight-corner (trimmed) vertices of a finite graph `G`. -/
def trimmedFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Finset V :=
  Finset.univ.filter (fun v ↦ ¬ G.IsTightCorner v)

lemma trimmedFinset_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    G.trimmedFinset = Finset.univ.filter (fun v ↦ ¬ G.IsTightCorner v) := by
  unfold trimmedFinset; rfl

@[simp, grind =]
lemma mem_trimmedFinset {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v : V} : v ∈ G.trimmedFinset ↔ ¬ G.IsTightCorner v := by
  simp [trimmedFinset_def]

/-- `trimmedFinset` is the complement of `tightCorners` in `Finset.univ`. -/
theorem trimmedFinset_eq_sdiff (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : G.trimmedFinset = Finset.univ \ G.tightCorners := by
  ext v
  simp

/-- Cardinality of the tight-corner subtype equals `G.tightCorners.card`. -/
theorem natCard_tightCornerSubtype_eq_card_tightCorners (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    Nat.card {v : V // G.IsTightCorner v} = G.tightCorners.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype G.tightCorners (fun _ ↦ mem_tightCorners)]

/-- Cardinality of the trimmed-vertex subtype equals `G.trimmedFinset.card`. -/
theorem natCard_trimmedSubtype_eq_card_trimmedFinset (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :
    Nat.card {v : V // ¬ G.IsTightCorner v} = G.trimmedFinset.card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype G.trimmedFinset (fun _ ↦ mem_trimmedFinset)]

end TightCorners

/-! ### 2. Two-Hole Tight-Corner Invariance and Excursion Elimination -/

section TightCornerInvariance

variable {V T : Type*}

private lemma notMem_range_eq_or_eq_of_two_holes [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {D : T ↪ V} {u w : V}
    (hne : u ≠ w) (hu : u ∉ Set.range D) (hw : w ∉ Set.range D)
    {z : V} (hz : z ∉ Set.range D) : z = u ∨ z = w := by
  classical
  have hsub : ({u, w} : Finset V) ⊆ Finset.univ \ Finset.univ.image D := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
    rcases hx with rfl | rfl
    · exact fun t ht ↦ hu ⟨t, ht⟩
    · exact fun t ht ↦ hw ⟨t, ht⟩
  have hcard_sdiff : (Finset.univ \ Finset.univ.image D).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ D.injective, Finset.card_univ, hcard]
    omega
  have heq : ({u, w} : Finset V) = Finset.univ \ Finset.univ.image D :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hcard_sdiff])
  have hz' : z ∈ Finset.univ \ Finset.univ.image D := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
    exact fun t ht ↦ hz ⟨t, ht⟩
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hz'
  exact hz'

private lemma isTriSlideStep_unpack_holes {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {D D' : T ↪ V} (hstep : G.IsTriSlideStep D D') :
    ∃ t : T, ∃ u w : V, G.Adj (D t) u ∧ G.Adj (D t) w ∧ G.Adj u w ∧
      u ∉ Set.range D ∧ w ∉ Set.range D ∧ D' t = u ∧ (∀ s : T, s ≠ t → D' s = D s) ∧
      D t ∉ Set.range D' ∧ w ∉ Set.range D' ∧
      (∀ z : V, z ∉ Set.range D → z = u ∨ z = w) ∧
      (∀ z : V, z ∉ Set.range D' → z = D t ∨ z = w) := by
  obtain ⟨t, u, w, htu, htw, huw, hu, hw, hD't, hD'rest⟩ := isTriSlideStep_iff.mp hstep
  have hDt_not : D t ∉ Set.range D' := by
    rintro ⟨s, hs⟩
    by_cases hst : s = t
    · rw [hst, hD't] at hs
      exact htu.ne hs.symm
    · rw [hD'rest s hst] at hs
      exact hst (D.injective hs)
  have hw_not : w ∉ Set.range D' := by
    rintro ⟨s, hs⟩
    by_cases hst : s = t
    · rw [hst, hD't] at hs
      exact huw.ne hs
    · rw [hD'rest s hst] at hs
      exact hw ⟨s, hs⟩
  exact ⟨t, u, w, htu, htw, huw, hu, hw, hD't, hD'rest, hDt_not, hw_not,
    fun z hz ↦ notMem_range_eq_or_eq_of_two_holes hcard huw.ne hu hw hz,
    fun z hz ↦ notMem_range_eq_or_eq_of_two_holes hcard htw.ne hDt_not hw_not hz⟩

private lemma tightCorner_step_excursion {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {v : V} (hv : G.IsTightCorner v)
    {D D' : T ↪ V} {a : T} (hstep : G.IsTriSlideStep D D')
    (hv_not : v ∉ Set.range D) (hDa : G.Adj v (D a))
    (hholes : ∀ z : V, z ∉ Set.range D → z = v ∨ G.Adj v z) :
    (∀ s : T, s ≠ a → D' s = D s) ∧
      (D' a = v ∨ (v ∉ Set.range D' ∧ G.Adj v (D' a) ∧
        ∀ z : V, z ∉ Set.range D' → z = v ∨ G.Adj v z)) := by
  obtain ⟨t, u, w, htu, htw, huw, hu, hw, hD't, hD'rest, _, hw_not, hholesD, hholesD'⟩ :=
    isTriSlideStep_unpack_holes hcard hstep
  rcases hholesD v hv_not with hvu | hvw
  · have hw_adj : G.Adj v w :=
      (hholes w hw).resolve_left (fun hEq ↦ huw.ne (hvu.symm.trans hEq.symm))
    have hvDt : G.Adj v (D t) := hvu ▸ htu.symm
    have hDt_eq : D t = D a :=
      (hv.eq_or_eq_of_adj hDa hw_adj (fun h ↦ hw ⟨a, h⟩) hvDt).resolve_right
        (fun h ↦ hw ⟨t, h⟩)
    have hta : t = a := D.injective hDt_eq
    subst hta
    exact ⟨hD'rest, Or.inl (hD't.trans hvu.symm)⟩
  · have hu_adj : G.Adj v u :=
      (hholes u hu).resolve_left (fun hEq ↦ huw.ne (hEq.trans hvw))
    have hvDt : G.Adj v (D t) := hvw ▸ htw.symm
    have hDt_eq : D t = D a :=
      (hv.eq_or_eq_of_adj hDa hu_adj (fun h ↦ hu ⟨a, h⟩) hvDt).resolve_right
        (fun h ↦ hu ⟨t, h⟩)
    have hta : t = a := D.injective hDt_eq
    subst hta
    refine ⟨hD'rest, Or.inr ⟨hvw ▸ hw_not, hD't ▸ hu_adj, fun z hz ↦ ?_⟩⟩
    rcases hholesD' z hz with rfl | rfl
    · exact Or.inr hDa
    · exact Or.inl hvw.symm

/-- **Two-Hole Tight-Corner Invariance**: if `v` is a tight corner of `G` and configuration `C`
places tile `a` at `v` with two holes (`|V| = |T| + 2`), then any reachable `C'` either keeps `a`
at `v`, or places `a` at a neighbor of `v` while leaving holes at `v` and the other neighbor. -/
theorem IsTightCorner.reachable_invariant {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {v : V} (hv : G.IsTightCorner v)
    {C C' : T ↪ V} {a : T} (hCa : C a = v) (hr : G.TriSlideReachable C C') :
    C' a = v ∨ (v ∉ Set.range C' ∧ G.Adj v (C' a) ∧
      ∀ w : V, w ∉ Set.range C' → w = v ∨ G.Adj v w) := by
  rw [triSlideReachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Or.inl hCa
  | @tail D D' _ hstep ih =>
    rcases ih with hDa | ⟨hv_not, hDa_adj, hholes⟩
    · obtain ⟨t, u, w, htu, htw, _, _, _, hD't, hD'rest, hDt_not, _, _, hholesD'⟩ :=
        isTriSlideStep_unpack_holes hcard hstep
      by_cases hta : t = a
      · subst hta
        refine Or.inr ⟨hDa ▸ hDt_not, hD't ▸ (hDa ▸ htu), fun z hz ↦ ?_⟩
        rcases hholesD' z hz with rfl | rfl
        · exact Or.inl hDa
        · exact Or.inr (hDa ▸ htw)
      · exact Or.inl ((hD'rest a (Ne.symm hta)).trans hDa)
    · exact (tightCorner_step_excursion hcard hv hstep hv_not hDa_adj hholes).2

/-- Explicit-neighbor form of `IsTightCorner.reachable_invariant` for tight corner `v` with
distinct neighbors `n₁ ≠ n₂`. -/
theorem IsTightCorner.reachable_invariant_detail {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {v n₁ n₂ : V} (hv : G.IsTightCorner v)
    (hn₁ : G.Adj v n₁) (hn₂ : G.Adj v n₂) (hne : n₁ ≠ n₂) {C C' : T ↪ V} {a : T}
    (hCa : C a = v) (hr : G.TriSlideReachable C C') :
    C' a = v ∨ (v ∉ Set.range C' ∧ C' a ∈ ({n₁, n₂} : Set V) ∧
      ∀ w : V, w ∉ Set.range C' → w = v ∨ w ∈ ({n₁, n₂} : Set V)) := by
  refine (hv.reachable_invariant hcard hCa hr).imp_right fun ⟨hv_not, hCa_adj, hholes⟩ ↦ ?_
  refine ⟨hv_not, ?_, fun w hw ↦ (hholes w hw).imp_right fun hw_adj ↦ ?_⟩
  · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv.eq_or_eq_of_adj hn₁ hn₂ hne hCa_adj
  · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv.eq_or_eq_of_adj hn₁ hn₂ hne hw_adj

/-- Corollary of `IsTightCorner.reachable_invariant`: tile `a` never leaves `v` unless `v` becomes
a hole. -/
theorem IsTightCorner.reachable_eq_or_notMem_range {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {v : V} (hv : G.IsTightCorner v)
    {C C' : T ↪ V} {a : T} (hCa : C a = v) (hr : G.TriSlideReachable C C') :
    C' a = v ∨ v ∉ Set.range C' :=
  (hv.reachable_invariant hcard hCa hr).imp_right And.left

/-- `G.IsTriSlideStepChain C₁ C₂ Ds` asserts that `Ds : List (T ↪ V)` records the successive
configurations of a legal triangular-slide trajectory from `C₁` to `C₂`. -/
def IsTriSlideStepChain (G : SimpleGraph V) : (T ↪ V) → (T ↪ V) → List (T ↪ V) → Prop
  | C₁, C₂, [] => C₁ = C₂
  | C₁, C₂, D :: Ds => G.IsTriSlideStep C₁ D ∧ G.IsTriSlideStepChain D C₂ Ds

@[simp, grind =]
lemma isTriSlideStepChain_nil {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.IsTriSlideStepChain C₁ C₂ [] ↔ C₁ = C₂ := by
  unfold IsTriSlideStepChain; rfl

@[simp, grind =]
lemma isTriSlideStepChain_cons {G : SimpleGraph V} {C₁ C₂ D : T ↪ V} {Ds : List (T ↪ V)} :
    G.IsTriSlideStepChain C₁ C₂ (D :: Ds) ↔
      G.IsTriSlideStep C₁ D ∧ G.IsTriSlideStepChain D C₂ Ds := by
  conv_lhs => unfold IsTriSlideStepChain; rfl

private lemma IsTriSlideStepChain.snoc {G : SimpleGraph V} {C₁ C₂ C₃ : T ↪ V} {Ds : List (T ↪ V)}
    (h₁₂ : G.IsTriSlideStepChain C₁ C₂ Ds) (h₂₃ : G.IsTriSlideStep C₂ C₃) :
    G.IsTriSlideStepChain C₁ C₃ (Ds ++ [C₃]) := by
  induction Ds generalizing C₁ with
  | nil =>
    subst h₁₂
    exact ⟨h₂₃, rfl⟩
  | cons D Ds ih =>
    exact ⟨h₁₂.1, ih h₁₂.2⟩

/-- Multi-step triangular-slide reachability holds iff there exists a finite legal step chain. -/
theorem triSlideReachable_iff_exists_isTriSlideStepChain {G : SimpleGraph V} {C₁ C₂ : T ↪ V} :
    G.TriSlideReachable C₁ C₂ ↔
      ∃ Ds : List (T ↪ V), G.IsTriSlideStepChain C₁ C₂ Ds := by
  rw [triSlideReachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨Ds, hDs⟩ := ih
      exact ⟨Ds ++ [_], hDs.snoc hstep⟩
  · rintro ⟨Ds, hDs⟩
    induction Ds generalizing C₁ with
    | nil =>
      subst hDs
      exact .refl
    | cons _ _ ih =>
      exact .head hDs.1 (ih hDs.2)

private lemma isTriSlideStepChain_excursion_shortcut {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {v : V} (hv : G.IsTightCorner v)
    {C₁ C₂ : T ↪ V} {a : T} (hCa : C₁ a = v) (hv_C₂ : v ∈ Set.range C₂) :
    ∀ {L : List (T ↪ V)} {D : T ↪ V}, G.IsTriSlideStepChain D C₂ L →
      (∀ s : T, s ≠ a → D s = C₁ s) → v ∉ Set.range D → G.Adj v (D a) →
      (∀ z : V, z ∉ Set.range D → z = v ∨ G.Adj v z) →
      ∃ L' : List (T ↪ V), L'.length ≤ L.length ∧ G.IsTriSlideStepChain C₁ C₂ L'
  | [], D, hL, _, hv_not, _, _ => by
    have hEq : D = C₂ := hL
    exact (hv_not (hEq ▸ hv_C₂)).elim
  | D₁ :: L', D, hL, hrest, hv_not, hDa_adj, hholes => by
    rcases hL with ⟨hstep, hchain⟩
    obtain ⟨hD₁rest, h_inv⟩ :=
      tightCorner_step_excursion hcard hv hstep hv_not hDa_adj hholes
    have hrest₁ : ∀ s : T, s ≠ a → D₁ s = C₁ s :=
      fun s hs ↦ (hD₁rest s hs).trans (hrest s hs)
    rcases h_inv with hD₁a | ⟨hv_not₁, hD₁a_adj, hholes₁⟩
    · have hEq : D₁ = C₁ := by
        ext s
        by_cases hs : s = a
        · rw [hs, hD₁a, hCa]
        · exact hrest₁ s hs
      exact ⟨L', Nat.le_succ _, hEq ▸ hchain⟩
    · obtain ⟨L'', hlen, hchain''⟩ := isTriSlideStepChain_excursion_shortcut
        hcard hv hCa hv_C₂ hchain hrest₁ hv_not₁ hD₁a_adj hholes₁
      exact ⟨L'', hlen.trans (Nat.le_succ _), hchain''⟩

private lemma exists_clean_isTriSlideStepChain {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) :
    ∀ n : ℕ, ∀ (C₁ C₂ : T ↪ V) (Ds : List (T ↪ V)),
      Ds.length = n → G.tightCornerSet ⊆ Set.range C₁ → G.tightCornerSet ⊆ Set.range C₂ →
      G.IsTriSlideStepChain C₁ C₂ Ds →
      ∃ Ds' : List (T ↪ V), G.IsTriSlideStepChain C₁ C₂ Ds' ∧
        ∀ D ∈ Ds', G.tightCornerSet ⊆ Set.range D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro C₁ C₂ Ds hlen h₁ h₂ hDs
    cases Ds with
    | nil => exact ⟨[], hDs, by simp⟩
    | cons D Ds_rest =>
      rcases hDs with ⟨hstep, hchain⟩
      classical
      by_cases hD : G.tightCornerSet ⊆ Set.range D
      · obtain ⟨Ds', hchain', hclean'⟩ :=
          ih Ds_rest.length (by simp [← hlen]) D C₂ Ds_rest rfl hD h₂ hchain
        refine ⟨D :: Ds', ⟨hstep, hchain'⟩, fun E hE ↦ ?_⟩
        rcases List.mem_cons.mp hE with rfl | hE'
        · exact hD
        · exact hclean' E hE'
      · simp only [Set.subset_def, mem_tightCornerSet_iff, not_forall] at hD
        obtain ⟨v, hv, hv_not⟩ := hD
        obtain ⟨a, hCa⟩ : v ∈ Set.range C₁ := h₁ hv
        obtain ⟨t, u, w, htu, htw, _, _, _, hDt, hDrest, _, _, _, hholesD⟩ :=
          isTriSlideStep_unpack_holes hcard hstep
        have hta : t = a := by
          by_contra hne
          exact hv_not ⟨a, (hDrest a (Ne.symm hne)).trans hCa⟩
        have hv_adj_Da : G.Adj v (D a) := (hta ▸ hDt) ▸ (hCa ▸ (hta ▸ htu))
        have hholes' : ∀ z : V, z ∉ Set.range D → z = v ∨ G.Adj v z := by
          intro z hz
          rcases hholesD z hz with rfl | rfl
          · exact Or.inl (hta ▸ hCa)
          · exact Or.inr (hCa ▸ (hta ▸ htw))
        obtain ⟨L', hL'_len, hL'_chain⟩ := isTriSlideStepChain_excursion_shortcut hcard hv hCa
          (h₂ hv) hchain (fun s hs ↦ hDrest s fun hEq ↦ hs (hEq.trans hta))
          hv_not hv_adj_Da hholes'
        have hlt : L'.length < n := by
          rw [← hlen]
          simp only [List.length_cons]
          omega
        exact ih L'.length hlt C₁ C₂ L' rfl h₁ h₂ hL'_chain

private def trimmedView {G : SimpleGraph V} (C₀ D : T ↪ V)
    (h : ∀ t : T, ¬ G.IsTightCorner (C₀ t) → ¬ G.IsTightCorner (D t)) :
    {t : T // ¬ G.IsTightCorner (C₀ t)} ↪ {v : V // ¬ G.IsTightCorner v} where
  toFun t := ⟨D t.1, h t.1 t.2⟩
  inj' _ _ hEq := Subtype.ext (D.injective (congrArg Subtype.val hEq))

private lemma isTriSlideStep_clean {G : SimpleGraph V} {C₀ D₁ D₂ : T ↪ V}
    (h₁ : G.tightCornerSet ⊆ Set.range D₁) (h₂ : G.tightCornerSet ⊆ Set.range D₂)
    (hstep : G.IsTriSlideStep D₁ D₂)
    (hC₁ : ∀ t : T, ¬ G.IsTightCorner (C₀ t) ↔ ¬ G.IsTightCorner (D₁ t)) :
    (∀ v : V, G.IsTightCorner v → ∀ t : T, D₁ t = v ↔ D₂ t = v) ∧
      ∃ hC₂ : (∀ t : T, ¬ G.IsTightCorner (C₀ t) ↔ ¬ G.IsTightCorner (D₂ t)),
        G.trimmedGraph.IsTriSlideStep
          (trimmedView C₀ D₁ fun t ↦ (hC₁ t).mp)
          (trimmedView C₀ D₂ fun t ↦ (hC₂ t).mp) := by
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hD₂a, hD₂rest⟩ := isTriSlideStep_iff.mp hstep
  have hu_not : ¬ G.IsTightCorner u := fun h ↦ hu (h₁ h)
  have hw_not : ¬ G.IsTightCorner w := fun h ↦ hw (h₁ h)
  have hDa_not : ¬ G.IsTightCorner (D₁ a) := by
    intro h
    obtain ⟨t, ht⟩ := h₂ h
    by_cases hta : t = a
    · exact hau.ne ((hta ▸ ht).symm.trans hD₂a)
    · exact hta (D₁.injective ((hD₂rest t hta).symm.trans ht))
  have h_occ : ∀ v : V, G.IsTightCorner v → ∀ t : T, D₁ t = v ↔ D₂ t = v := by
    intro v hv t
    by_cases hta : t = a
    · subst hta
      exact ⟨fun h ↦ (hDa_not (h ▸ hv)).elim, fun h ↦ (hu_not ((hD₂a ▸ h) ▸ hv)).elim⟩
    · rw [hD₂rest t hta]
  have h_trim : ∀ t : T, ¬ G.IsTightCorner (D₁ t) ↔ ¬ G.IsTightCorner (D₂ t) := by
    intro t
    by_cases hta : t = a
    · subst hta
      exact ⟨fun _ ↦ hD₂a ▸ hu_not, fun _ ↦ hDa_not⟩
    · rw [hD₂rest t hta]
  have hC₂ : ∀ t : T, ¬ G.IsTightCorner (C₀ t) ↔ ¬ G.IsTightCorner (D₂ t) :=
    fun t ↦ (hC₁ t).trans (h_trim t)
  refine ⟨h_occ, hC₂, isTriSlideStep_iff.mpr ?_⟩
  refine ⟨⟨a, (hC₁ a).mpr hDa_not⟩, ⟨u, hu_not⟩, ⟨w, hw_not⟩, hau, haw, huw, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨t, _⟩, ht⟩
    exact hu ⟨t, congrArg Subtype.val ht⟩
  · rintro ⟨⟨t, _⟩, ht⟩
    exact hw ⟨t, congrArg Subtype.val ht⟩
  · exact Subtype.ext hD₂a
  · intro s hs
    exact Subtype.ext (hD₂rest s.1 fun hEq ↦ hs (Subtype.ext hEq))

private lemma isTriSlideStepChain_clean_props {G : SimpleGraph V} {C₀ : T ↪ V} :
    ∀ {Ds : List (T ↪ V)} {D₁ C₂ : T ↪ V},
      G.tightCornerSet ⊆ Set.range D₁ → (∀ D ∈ Ds, G.tightCornerSet ⊆ Set.range D) →
      G.IsTriSlideStepChain D₁ C₂ Ds →
      (hC₁ : ∀ t : T, ¬ G.IsTightCorner (C₀ t) ↔ ¬ G.IsTightCorner (D₁ t)) →
      (∀ v : V, G.IsTightCorner v → ∀ t : T, D₁ t = v ↔ C₂ t = v) ∧
        ∃ hC₂ : (∀ t : T, ¬ G.IsTightCorner (C₀ t) ↔ ¬ G.IsTightCorner (C₂ t)),
          G.trimmedGraph.TriSlideReachable
            (trimmedView C₀ D₁ fun t ↦ (hC₁ t).mp)
            (trimmedView C₀ C₂ fun t ↦ (hC₂ t).mp)
  | [], D₁, C₂, _, _, hDs, hC₁ => by
    have hEq : D₁ = C₂ := hDs
    subst hEq
    exact ⟨fun _ _ _ ↦ Iff.rfl, hC₁, TriSlideReachable.refl _⟩
  | D :: Ds_rest, D₁, C₂, h₁, hclean, hDs, hC₁ => by
    rcases hDs with ⟨hstep, hchain⟩
    have hD : G.tightCornerSet ⊆ Set.range D := hclean D List.mem_cons_self
    obtain ⟨h_occ_step, hCD, hstep_tr⟩ := isTriSlideStep_clean h₁ hD hstep hC₁
    obtain ⟨h_occ_rest, hC₂, hr_tr⟩ := isTriSlideStepChain_clean_props hD
      (fun E hE ↦ hclean E (List.mem_cons_of_mem _ hE)) hchain hCD
    exact ⟨fun v hv t ↦ (h_occ_step v hv t).trans (h_occ_rest v hv t),
      hC₂, (TriSlideReachable.of_step hstep_tr).trans hr_tr⟩

/-- **Excursion-Step Occupant Identity**: if `C₁` and `C₂` have no holes in `tightCornerSet G`
and `G.TriSlideReachable C₁ C₂` in a two-hole puzzle, then every tight corner holds the exact same
tile in `C₁` and `C₂`. -/
theorem tightCorner_mem_iff_of_triSlideReachable {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {C₁ C₂ : T ↪ V}
    (h₁ : G.tightCornerSet ⊆ Set.range C₁) (h₂ : G.tightCornerSet ⊆ Set.range C₂)
    (hr : G.TriSlideReachable C₁ C₂) {v : V} (hv : G.IsTightCorner v) (t : T) :
    C₁ t = v ↔ C₂ t = v := by
  obtain ⟨Ds, hDs⟩ := triSlideReachable_iff_exists_isTriSlideStepChain.mp hr
  obtain ⟨Ds', hDs', hclean⟩ :=
    exists_clean_isTriSlideStepChain hcard Ds.length C₁ C₂ Ds rfl h₁ h₂ hDs
  exact (isTriSlideStepChain_clean_props h₁ hclean hDs' (fun _ ↦ Iff.rfl)).1 v hv t

/-- Equivalence of trimmed-tile status for reachable tight-corner-clean configurations. -/
theorem trimmed_mem_iff_of_triSlideReachable {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {C₁ C₂ : T ↪ V}
    (h₁ : G.tightCornerSet ⊆ Set.range C₁) (h₂ : G.tightCornerSet ⊆ Set.range C₂)
    (hr : G.TriSlideReachable C₁ C₂) (t : T) :
    ¬ G.IsTightCorner (C₁ t) ↔ ¬ G.IsTightCorner (C₂ t) := by
  refine not_iff_not.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact ((tightCorner_mem_iff_of_triSlideReachable hcard h₁ h₂ hr h t).mp rfl) ▸ h
  · exact ((tightCorner_mem_iff_of_triSlideReachable hcard h₁ h₂ hr h t).mpr rfl) ▸ h

/-- **Excursion-Elimination Trimmed Reachability**: reachable two-hole configurations with no holes
in tight corners restrict to reachable configurations on `G.trimmedGraph`. -/
theorem TriSlideReachable.trimmedGraph {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2) {C₁ C₂ : T ↪ V}
    (h₁ : G.tightCornerSet ⊆ Set.range C₁) (h₂ : G.tightCornerSet ⊆ Set.range C₂)
    (hr : G.TriSlideReachable C₁ C₂) :
    G.trimmedGraph.TriSlideReachable
      (restrictSubboard C₁ {v : V | ¬ G.IsTightCorner v})
      ((Equiv.subtypeEquivRight
        (trimmed_mem_iff_of_triSlideReachable hcard h₁ h₂ hr)).toEmbedding.trans
        (restrictSubboard C₂ {v : V | ¬ G.IsTightCorner v})) := by
  obtain ⟨Ds, hDs⟩ := triSlideReachable_iff_exists_isTriSlideStepChain.mp hr
  obtain ⟨Ds', hDs', hclean⟩ :=
    exists_clean_isTriSlideStepChain hcard Ds.length C₁ C₂ Ds rfl h₁ h₂ hDs
  obtain ⟨_, _, hr_tr⟩ := isTriSlideStepChain_clean_props h₁ hclean hDs' (fun _ ↦ Iff.rfl)
  have hL :
      trimmedView C₁ C₁ (fun _ h ↦ h) = restrictSubboard C₁ {v : V | ¬ G.IsTightCorner v} := by
    ext t
    change C₁ t.1 = (restrictSubboard C₁ {v : V | ¬ G.IsTightCorner v} t).1
    rw [restrictSubboard_apply]
  have hR : trimmedView C₁ C₂ (fun t h ↦
      (trimmed_mem_iff_of_triSlideReachable hcard h₁ h₂ hr t).mp h) =
      (Equiv.subtypeEquivRight
        (trimmed_mem_iff_of_triSlideReachable hcard h₁ h₂ hr)).toEmbedding.trans
        (restrictSubboard C₂ {v : V | ¬ G.IsTightCorner v}) := by
    ext t
    change C₂ t.1 = (restrictSubboard C₂ {v : V | ¬ G.IsTightCorner v} _).1
    rw [restrictSubboard_apply]
    rfl
  rwa [hL, hR] at hr_tr

end TightCornerInvariance

end SimpleGraph

end

public section

namespace SimpleGraph

/-! ### 3. Trimmed-Board Component Count Reduction -/

section TrimmedComponentCounting

variable {V T T_tr : Type*}

private lemma isTriNonIsolated_precomp_equiv {G : SimpleGraph V} {T₁ T₂ : Type*} (ψ : T₁ ≃ T₂)
    {C : T₂ ↪ V} (h : G.IsTriNonIsolated C) :
    G.IsTriNonIsolated (ψ.toEmbedding.trans C) := by
  rw [isTriNonIsolated_iff_exists_triangle] at h ⊢
  obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := h
  refine ⟨ψ.symm a, u, w, by simpa using hau, by simpa using haw, huw, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    exact hu ⟨ψ t, ht⟩
  · rintro ⟨t, ht⟩
    exact hw ⟨ψ t, ht⟩

private lemma exists_clean_reachable_of_isTriNonIsolated {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    {C : T ↪ V} (hC : G.IsTriNonIsolated C) :
    ∃ C' : T ↪ V, G.TriSlideReachable C C' ∧ G.tightCornerSet ⊆ Set.range C' := by
  classical
  by_cases hclean : G.tightCornerSet ⊆ Set.range C
  · exact ⟨C, TriSlideReachable.refl C, hclean⟩
  · simp only [Set.subset_def, mem_tightCornerSet_iff, not_forall] at hclean
    obtain ⟨v, hv, hv_not⟩ := hclean
    obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hC
    have hv_uw : v = u ∨ v = w :=
      notMem_range_eq_or_eq_of_two_holes hcard huw.ne hu hw hv_not
    let C' : T ↪ V :=
      { toFun t := if t = a then v else C t
        inj' t₁ t₂ h := by
          by_cases h₁ : t₁ = a <;> by_cases h₂ : t₂ = a <;> simp only [h₁, h₂, ↓reduceIte] at h
          exacts [h₁.trans h₂.symm, (hv_not ⟨t₂, h.symm⟩).elim,
            (hv_not ⟨t₁, h⟩).elim, C.injective h] }
    have hC'a : C' a = v := by change (if a = a then v else C a) = v; simp
    have hC'rest : ∀ t : T, t ≠ a → C' t = C t := fun t ht ↦ by
      change (if t = a then v else C t) = C t; simp [ht]
    have hstep : G.IsTriSlideStep C C' := by
      rcases hv_uw with rfl | rfl
      · exact isTriSlideStep_iff.mpr ⟨a, v, w, hau, haw, huw, hv_not, hw, hC'a, hC'rest⟩
      · exact isTriSlideStep_iff.mpr ⟨a, v, u, haw, hau, huw.symm, hv_not, hu, hC'a, hC'rest⟩
    refine ⟨C', TriSlideReachable.of_step hstep, fun x hx ↦ ?_⟩
    by_contra hx_not
    have hadj_vx : G.Adj v x := by
      by_cases hx_C : x ∈ Set.range C
      · obtain ⟨t, rfl⟩ := hx_C
        by_cases hta : t = a
        · subst hta
          rcases hv_uw with rfl | rfl
          · exact hau.symm
          · exact haw.symm
        · exact (hx_not ⟨t, (hC'rest t hta).trans rfl⟩).elim
      · rcases notMem_range_eq_or_eq_of_two_holes hcard huw.ne hu hw hx_C with rfl | rfl <;>
          rcases hv_uw with rfl | rfl
        · exact (hx_not ⟨a, hC'a⟩).elim
        · exact huw.symm
        · exact huw
        · exact (hx_not ⟨a, hC'a⟩).elim
    exact hind v x hv hx hadj_vx

private lemma isTriNonIsolated_restrictSubboard_of_clean {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z)
    {C : T ↪ V} (hclean : G.tightCornerSet ⊆ Set.range C) (hC : G.IsTriNonIsolated C) :
    G.trimmedGraph.IsTriNonIsolated (restrictSubboard C {v : V | ¬ G.IsTightCorner v}) := by
  classical
  obtain ⟨a, u, w, hau, haw, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hC
  have hu_not : ¬ G.IsTightCorner u := fun h ↦ hu (hclean h)
  have hw_not : ¬ G.IsTightCorner w := fun h ↦ hw (hclean h)
  have hu_range : ⟨u, hu_not⟩ ∉
      Set.range (restrictSubboard C {v : V | ¬ G.IsTightCorner v}) := by
    rintro ⟨⟨t, _⟩, ht⟩
    exact hu ⟨t, by simpa [restrictSubboard_apply] using congrArg Subtype.val ht⟩
  have hw_range : ⟨w, hw_not⟩ ∉
      Set.range (restrictSubboard C {v : V | ¬ G.IsTightCorner v}) := by
    rintro ⟨⟨t, _⟩, ht⟩
    exact hw ⟨t, by simpa [restrictSubboard_apply] using congrArg Subtype.val ht⟩
  by_cases ha_tc : G.IsTightCorner (C a)
  · have hns := ha_tc.neighborSet_eq_of_adj_ne hau haw huw.ne
    obtain ⟨z, hz_not, huz, hwz⟩ := htri (C a) u w ha_tc huw.ne hns
    have hz_range : z ∈ Set.range C := by
      by_contra hz_n
      rcases notMem_range_eq_or_eq_of_two_holes hcard huw.ne hu hw hz_n with rfl | rfl
      · exact huz.ne rfl
      · exact hwz.ne rfl
    obtain ⟨b, hb⟩ := hz_range
    refine isTriNonIsolated_iff_exists_triangle.mpr
      ⟨⟨b, hb ▸ hz_not⟩, ⟨u, hu_not⟩, ⟨w, hw_not⟩, ?_, ?_, huw, hu_range, hw_range⟩
    · rw [trimmedGraph_adj, restrictSubboard_apply]
      exact hb ▸ huz.symm
    · rw [trimmedGraph_adj, restrictSubboard_apply]
      exact hb ▸ hwz.symm
  · refine isTriNonIsolated_iff_exists_triangle.mpr
      ⟨⟨a, ha_tc⟩, ⟨u, hu_not⟩, ⟨w, hw_not⟩, ?_, ?_, huw, hu_range, hw_range⟩
    · rw [trimmedGraph_adj, restrictSubboard_apply]; exact hau
    · rw [trimmedGraph_adj, restrictSubboard_apply]; exact haw

private noncomputable def cleanOccupant {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) : {v : V // G.IsTightCorner v} ↪ T where
  toFun v := Classical.choose (hclean v.2)
  inj' v₁ v₂ h := by
    have h₁ : C (Classical.choose (hclean v₁.2)) = v₁.1 := Classical.choose_spec (hclean v₁.2)
    have h₂ : C (Classical.choose (hclean v₂.2)) = v₂.1 := Classical.choose_spec (hclean v₂.2)
    exact Subtype.ext (h₁.symm.trans ((congrArg C h).trans h₂))

private lemma cleanOccupant_apply {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) (v : {v : V // G.IsTightCorner v}) :
    C (cleanOccupant C hclean v) = v.1 :=
  Classical.choose_spec (hclean v.2)

private lemma mem_range_cleanOccupant_iff {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) {t : T} :
    t ∈ Set.range (cleanOccupant C hclean) ↔ G.IsTightCorner (C t) := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [cleanOccupant_apply]
    exact v.2
  · intro ht
    exact ⟨⟨C t, ht⟩, C.injective (cleanOccupant_apply C hclean ⟨C t, ht⟩)⟩

private noncomputable def splitTrimmed {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) :
    {t : T // t ∉ Set.range (cleanOccupant C hclean)} ↪ {v : V // ¬ G.IsTightCorner v} where
  toFun t := ⟨C t.1, fun h ↦ t.2 ((mem_range_cleanOccupant_iff C hclean).mpr h)⟩
  inj' _ _ h := Subtype.ext (C.injective (congrArg Subtype.val h))

private lemma splitTrimmed_eq_comp {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) :
    splitTrimmed C hclean =
      (Equiv.subtypeEquivRight (fun t ↦ by
        simp only [Set.mem_ofPred_eq, mem_range_cleanOccupant_iff C hclean])).toEmbedding.trans
        (restrictSubboard C {v : V | ¬ G.IsTightCorner v}) := by
  ext t
  change C t.1 = (restrictSubboard C {v : V | ¬ G.IsTightCorner v} _).1
  rw [restrictSubboard_apply]
  rfl

private noncomputable def glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}) : T ↪ V where
  toFun t :=
    let _ := Classical.propDecidable (t ∈ Set.range α)
    if ht : t ∈ Set.range α then (Classical.choose ht).1 else (D ⟨t, ht⟩).1
  inj' := by
    classical
    intro t₁ t₂ h
    by_cases h₁ : t₁ ∈ Set.range α <;> by_cases h₂ : t₂ ∈ Set.range α <;>
      simp only [h₁, h₂, ↓reduceDIte] at h
    · have hv₁ : α (Classical.choose h₁) = t₁ := Classical.choose_spec h₁
      have hv₂ : α (Classical.choose h₂) = t₂ := Classical.choose_spec h₂
      rw [← hv₁, ← hv₂, Subtype.ext h]
    · exact ((D ⟨t₂, h₂⟩).2 (h ▸ (Classical.choose h₁).2)).elim
    · exact ((D ⟨t₁, h₁⟩).2 (h.symm ▸ (Classical.choose h₂).2)).elim
    · exact congrArg Subtype.val (D.injective (Subtype.ext h))

private lemma glueConfig_apply_of_mem {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v})
    (v : {v : V // G.IsTightCorner v}) :
    glueConfig α D (α v) = v.1 := by
  classical
  have hmem : α v ∈ Set.range α := ⟨v, rfl⟩
  change (let _ := Classical.propDecidable (α v ∈ Set.range α); if ht : α v ∈ Set.range α then
    (Classical.choose ht).1 else (D ⟨α v, ht⟩).1) = v.1
  simp only [hmem, ↓reduceDIte]
  exact congrArg Subtype.val (α.injective (Classical.choose_spec hmem))

private lemma glueConfig_apply_of_notMem {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v})
    {t : T} (ht : t ∉ Set.range α) :
    glueConfig α D t = (D ⟨t, ht⟩).1 := by
  classical
  change (let _ := Classical.propDecidable (t ∈ Set.range α); if h : t ∈ Set.range α then
    (Classical.choose h).1 else (D ⟨t, h⟩).1) = (D ⟨t, ht⟩).1
  simp only [ht, ↓reduceDIte]

private lemma tightCornerSet_subset_range_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}) :
    G.tightCornerSet ⊆ Set.range (glueConfig α D) :=
  fun v hv ↦ ⟨α ⟨v, hv⟩, glueConfig_apply_of_mem α D ⟨v, hv⟩⟩

private lemma cleanOccupant_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}) :
    cleanOccupant (glueConfig α D) (tightCornerSet_subset_range_glueConfig α D) = α := by
  ext v
  apply (glueConfig α D).injective
  rw [cleanOccupant_apply, glueConfig_apply_of_mem]

private lemma glueConfig_splitTrimmed {G : SimpleGraph V} (C : T ↪ V)
    (hclean : G.tightCornerSet ⊆ Set.range C) :
    glueConfig (cleanOccupant C hclean) (splitTrimmed C hclean) = C := by
  classical
  ext t
  by_cases ht : t ∈ Set.range (cleanOccupant C hclean)
  · obtain ⟨v, rfl⟩ := ht
    rw [glueConfig_apply_of_mem, cleanOccupant_apply]
  · rw [glueConfig_apply_of_notMem _ _ ht]
    rfl

private lemma notMem_range_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    (D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v})
    {u : V} (hu_tc : ¬ G.IsTightCorner u) (hu : ⟨u, hu_tc⟩ ∉ Set.range D) :
    u ∉ Set.range (glueConfig α D) := by
  classical
  rintro ⟨t, ht⟩
  by_cases hmem : t ∈ Set.range α
  · obtain ⟨v, rfl⟩ := hmem
    rw [glueConfig_apply_of_mem] at ht
    exact hu_tc (ht ▸ v.2)
  · rw [glueConfig_apply_of_notMem α D hmem] at ht
    exact hu ⟨⟨t, hmem⟩, Subtype.ext ht⟩

private lemma isTriNonIsolated_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    {D : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}}
    (hD : G.trimmedGraph.IsTriNonIsolated D) :
    G.IsTriNonIsolated (glueConfig α D) := by
  obtain ⟨⟨a, ha⟩, ⟨u, hu_tc⟩, ⟨w, hw_tc⟩, hau, haw, huw, hu, hw⟩ :=
    isTriNonIsolated_iff_exists_triangle.mp hD
  refine isTriNonIsolated_iff_exists_triangle.mpr ⟨a, u, w, ?_, ?_, huw,
    notMem_range_glueConfig α D hu_tc hu, notMem_range_glueConfig α D hw_tc hw⟩
  · rw [glueConfig_apply_of_notMem α D ha]; exact hau
  · rw [glueConfig_apply_of_notMem α D ha]; exact haw

private lemma isTriSlideStep_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    {D₁ D₂ : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}}
    (hstep : G.trimmedGraph.IsTriSlideStep D₁ D₂) :
    G.IsTriSlideStep (glueConfig α D₁) (glueConfig α D₂) := by
  obtain ⟨⟨a, ha⟩, ⟨u, hu_tc⟩, ⟨w, hw_tc⟩, hau, haw, huw, hu, hw, hD₂a, hD₂rest⟩ :=
    isTriSlideStep_iff.mp hstep
  refine isTriSlideStep_iff.mpr ⟨a, u, w, ?_, ?_, huw,
    notMem_range_glueConfig α D₁ hu_tc hu, notMem_range_glueConfig α D₁ hw_tc hw, ?_, fun t ht ↦ ?_⟩
  · rw [glueConfig_apply_of_notMem α D₁ ha]; exact hau
  · rw [glueConfig_apply_of_notMem α D₁ ha]; exact haw
  · rw [glueConfig_apply_of_notMem α D₂ ha]; exact congrArg Subtype.val hD₂a
  · classical
    by_cases ht_mem : t ∈ Set.range α
    · obtain ⟨v, rfl⟩ := ht_mem
      rw [glueConfig_apply_of_mem, glueConfig_apply_of_mem]
    · rw [glueConfig_apply_of_notMem α D₂ ht_mem, glueConfig_apply_of_notMem α D₁ ht_mem]
      exact congrArg Subtype.val (hD₂rest ⟨t, ht_mem⟩ fun hEq ↦ ht (congrArg Subtype.val hEq))

private lemma triSlideReachable_glueConfig {G : SimpleGraph V}
    (α : {v : V // G.IsTightCorner v} ↪ T)
    {D₁ D₂ : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v}}
    (hr : G.trimmedGraph.TriSlideReachable D₁ D₂) :
    G.TriSlideReachable (glueConfig α D₁) (glueConfig α D₂) := by
  rw [triSlideReachable_iff_reflTransGen] at hr ⊢
  induction hr with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (isTriSlideStep_glueConfig α hstep)

private lemma eq_of_trimmed_eq {G : SimpleGraph V}
    {α₁ α₂ : {v : V // G.IsTightCorner v} ↪ T} (hα : α₁ = α₂)
    {D₁ : {t : T // t ∉ Set.range α₁} ↪ {v : V // ¬ G.IsTightCorner v}}
    {D₂ : {t : T // t ∉ Set.range α₂} ↪ {v : V // ¬ G.IsTightCorner v}}
    (h₁ : G.trimmedGraph.IsTriNonIsolated D₁) (h₂ : G.trimmedGraph.IsTriNonIsolated D₂)
    (hreach : G.trimmedGraph.TriSlideReachable
      D₂ ((Equiv.subtypeEquivRight (fun _ ↦ by rw [hα])).toEmbedding.trans D₁)) :
    ((⟨α₁, ⟨(G.trimmedGraph.triSlidePuzzleGraph _).connectedComponentMk D₁,
        mk_mem_triNonIsolatedComponents_iff.mpr h₁⟩⟩ :
      Σ α : ({v : V // G.IsTightCorner v} ↪ T),
        G.trimmedGraph.triNonIsolatedComponents {t : T // t ∉ Set.range α})) =
      ⟨α₂, ⟨(G.trimmedGraph.triSlidePuzzleGraph _).connectedComponentMk D₂,
        mk_mem_triNonIsolatedComponents_iff.mpr h₂⟩⟩ := by
  subst hα
  congr 1
  apply Subtype.ext
  exact ConnectedComponent.sound (triSlideReachable_iff.mp hreach.symm)

/-- Canonical decomposition of non-isolated two-hole components on `G` into tight-corner tile
assignments `α : {v : V // G.IsTightCorner v} ↪ T` and non-isolated components of
`G.trimmedGraph` on the remaining tiles `{t : T // t ∉ Set.range α}`. -/
noncomputable def triNonIsolatedComponentsEquivTrimmedSigma {G : SimpleGraph V} [Fintype V]
    [Fintype T] (hcard : Fintype.card V = Fintype.card T + 2)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    G.triNonIsolatedComponents T ≃
      Σ α : ({v : V // G.IsTightCorner v} ↪ T),
        G.trimmedGraph.triNonIsolatedComponents {t : T // t ∉ Set.range α} where
  toFun S :=
    let C₀ : T ↪ V := Classical.choose S.1.nonempty_supp
    have hC₀_mem : C₀ ∈ S.1.supp := Classical.choose_spec S.1.nonempty_supp
    have hC₀_non : G.IsTriNonIsolated C₀ :=
      mem_triNonIsolatedComponents_iff_forall.mp S.2 C₀ hC₀_mem
    let hclean_ex := exists_clean_reachable_of_isTriNonIsolated hcard hind hC₀_non
    let C : T ↪ V := Classical.choose hclean_ex
    have hC_spec := Classical.choose_spec hclean_ex
    have hC_non : G.IsTriNonIsolated C := IsTriNonIsolated.of_triSlideReachable hC_spec.1 hC₀_non
    have hD_non : G.trimmedGraph.IsTriNonIsolated (splitTrimmed C hC_spec.2) := by
      rw [splitTrimmed_eq_comp]
      exact isTriNonIsolated_precomp_equiv _
        (isTriNonIsolated_restrictSubboard_of_clean hcard htri hC_spec.2 hC_non)
    ⟨cleanOccupant C hC_spec.2,
      ⟨(G.trimmedGraph.triSlidePuzzleGraph _).connectedComponentMk (splitTrimmed C hC_spec.2),
        mk_mem_triNonIsolatedComponents_iff.mpr hD_non⟩⟩
  invFun p :=
    let D := Classical.choose p.2.1.nonempty_supp
    have hD_mem : D ∈ p.2.1.supp := Classical.choose_spec p.2.1.nonempty_supp
    have hD_non : G.trimmedGraph.IsTriNonIsolated D :=
      mem_triNonIsolatedComponents_iff_forall.mp p.2.2 D hD_mem
    ⟨(G.triSlidePuzzleGraph T).connectedComponentMk (glueConfig p.1 D),
      mk_mem_triNonIsolatedComponents_iff.mpr (isTriNonIsolated_glueConfig p.1 hD_non)⟩
  left_inv S := by
    dsimp only
    let C₀ : T ↪ V := Classical.choose S.1.nonempty_supp
    have hC₀_mem : C₀ ∈ S.1.supp := Classical.choose_spec S.1.nonempty_supp
    have hC₀_non : G.IsTriNonIsolated C₀ :=
      mem_triNonIsolatedComponents_iff_forall.mp S.2 C₀ hC₀_mem
    let hclean_ex := exists_clean_reachable_of_isTriNonIsolated hcard hind hC₀_non
    let C : T ↪ V := Classical.choose hclean_ex
    have hC_spec := Classical.choose_spec hclean_ex
    let D₀ := splitTrimmed C hC_spec.2
    let S_tr := (G.trimmedGraph.triSlidePuzzleGraph _).connectedComponentMk D₀
    let D := Classical.choose S_tr.nonempty_supp
    have hD_mem : D ∈ S_tr.supp := Classical.choose_spec S_tr.nonempty_supp
    have hr_D : G.trimmedGraph.TriSlideReachable D₀ D :=
      triSlideReachable_iff.mpr (ConnectedComponent.exact hD_mem.symm)
    have hr_glue : G.TriSlideReachable C (glueConfig (cleanOccupant C hC_spec.2) D) := by
      have hr' := triSlideReachable_glueConfig (cleanOccupant C hC_spec.2) hr_D
      rwa [glueConfig_splitTrimmed] at hr'
    apply Subtype.ext
    have hmkC : (G.triSlidePuzzleGraph T).connectedComponentMk C = S.1 :=
      (ConnectedComponent.sound (triSlideReachable_iff.mp hC_spec.1.symm)).trans hC₀_mem
    exact (ConnectedComponent.sound (triSlideReachable_iff.mp hr_glue.symm)).trans hmkC
  right_inv p := by
    rcases p with ⟨α, ⟨S_tr, hS_tr⟩⟩
    dsimp only
    let D₀ : {t : T // t ∉ Set.range α} ↪ {v : V // ¬ G.IsTightCorner v} :=
      Classical.choose S_tr.nonempty_supp
    have hD₀_mem : D₀ ∈ S_tr.supp := Classical.choose_spec S_tr.nonempty_supp
    let C₀ := glueConfig α D₀
    let S₀ := (G.triSlidePuzzleGraph T).connectedComponentMk C₀
    let C₁ := Classical.choose S₀.nonempty_supp
    have hC₁_mem : C₁ ∈ S₀.supp := Classical.choose_spec S₀.nonempty_supp
    have hC₁_non : G.IsTriNonIsolated C₁ :=
      mem_triNonIsolatedComponents_iff_forall.mp
        (mk_mem_triNonIsolatedComponents_iff.mpr (isTriNonIsolated_glueConfig α
          (mem_triNonIsolatedComponents_iff_forall.mp hS_tr D₀ hD₀_mem)))
        C₁ hC₁_mem
    let hclean_ex := exists_clean_reachable_of_isTriNonIsolated hcard hind hC₁_non
    let C := Classical.choose hclean_ex
    have hC_spec := Classical.choose_spec hclean_ex
    have hr_C₀C : G.TriSlideReachable C₀ C :=
      (triSlideReachable_iff.mpr (ConnectedComponent.exact hC₁_mem.symm)).trans hC_spec.1
    have hC₀_clean := tightCornerSet_subset_range_glueConfig α D₀
    have hα : cleanOccupant C hC_spec.2 = α := by
      ext v
      apply C₀.injective
      rw [glueConfig_apply_of_mem]
      exact (tightCorner_mem_iff_of_triSlideReachable hcard hC₀_clean hC_spec.2 hr_C₀C v.2
        (cleanOccupant C hC_spec.2 v)).mpr (cleanOccupant_apply C hC_spec.2 v)
    have h_trim := TriSlideReachable.trimmedGraph hcard hC₀_clean hC_spec.2 hr_C₀C
    have hr_tr : G.trimmedGraph.TriSlideReachable D₀
        ((Equiv.subtypeEquivRight (fun _ ↦ by rw [hα])).toEmbedding.trans
          (splitTrimmed C hC_spec.2)) := by
      have hiff : ∀ t : T, t ∉ Set.range α ↔ ¬ G.IsTightCorner (C₀ t) := by
        intro t
        have h' := mem_range_cleanOccupant_iff C₀ hC₀_clean (t := t)
        rw [cleanOccupant_glueConfig] at h'
        exact not_congr h'
      have hpre := h_trim.precomp_embedding (Equiv.subtypeEquivRight hiff).toEmbedding
      have hL : (Equiv.subtypeEquivRight hiff).toEmbedding.trans
          (restrictSubboard C₀ {v : V | ¬ G.IsTightCorner v}) = D₀ := by
        ext ⟨t, ht⟩
        rw [Function.Embedding.trans_apply, restrictSubboard_apply]
        change C₀ t = (D₀ ⟨t, ht⟩).1
        exact glueConfig_apply_of_notMem α D₀ ht
      have hR : (Equiv.subtypeEquivRight hiff).toEmbedding.trans
          ((Equiv.subtypeEquivRight
            (trimmed_mem_iff_of_triSlideReachable
              hcard hC₀_clean hC_spec.2 hr_C₀C)).toEmbedding.trans
            (restrictSubboard C {v : V | ¬ G.IsTightCorner v})) =
          (Equiv.subtypeEquivRight (fun _ ↦ by rw [hα])).toEmbedding.trans
            (splitTrimmed C hC_spec.2) := by
        ext ⟨t, ht⟩
        rw [Function.Embedding.trans_apply, Function.Embedding.trans_apply,
          restrictSubboard_apply, Function.Embedding.trans_apply]
        rfl
      rwa [hL, hR] at hpre
    have hD_non : G.trimmedGraph.IsTriNonIsolated (splitTrimmed C hC_spec.2) := by
      rw [splitTrimmed_eq_comp]
      exact isTriNonIsolated_precomp_equiv _
        (isTriNonIsolated_restrictSubboard_of_clean hcard htri hC_spec.2
          (IsTriNonIsolated.of_triSlideReachable hr_C₀C
            (isTriNonIsolated_glueConfig α
              (mem_triNonIsolatedComponents_iff_forall.mp hS_tr D₀ hD₀_mem))))
    have hmkD₀ : (G.trimmedGraph.triSlidePuzzleGraph _).connectedComponentMk D₀ = S_tr := hD₀_mem
    have h_eq := eq_of_trimmed_eq hα hD_non
      (mem_triNonIsolatedComponents_iff_forall.mp hS_tr D₀ hD₀_mem) hr_tr
    simpa only [hmkD₀] using h_eq

private lemma mem_triNonIsolatedComponents_iso_iff {W₁ W₂ : Type*}
    {G₁ : SimpleGraph W₁} {G₂ : SimpleGraph W₂} (φ : G₁ ≃g G₂) {S : G₁.ConnectedComponent}
    (hS : S.supp.Nontrivial) : (φ.connectedComponentEquiv S).supp.Nontrivial := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hS
  refine ⟨φ x, ?_, φ y, ?_, fun h ↦ hxy (φ.injective h)⟩
  · rw [Iso.connectedComponentEquiv_apply]
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hx
  · rw [Iso.connectedComponentEquiv_apply]
    exact ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hy

private def triNonIsolatedComponentsEquivOfTileEquiv {W : Type*} {H : SimpleGraph W}
    {T₁ T₂ : Type*} (ψ : T₁ ≃ T₂) :
    H.triNonIsolatedComponents T₁ ≃ H.triNonIsolatedComponents T₂ where
  toFun S := ⟨(H.triSlideTileIso ψ).connectedComponentEquiv S.1, by
    rw [mem_triNonIsolatedComponents_iff_nontrivial]
    exact mem_triNonIsolatedComponents_iso_iff (H.triSlideTileIso ψ)
      (mem_triNonIsolatedComponents_iff_nontrivial.mp S.2)⟩
  invFun S := ⟨(H.triSlideTileIso ψ).connectedComponentEquiv.symm S.1, by
    rw [mem_triNonIsolatedComponents_iff_nontrivial]
    exact mem_triNonIsolatedComponents_iso_iff (H.triSlideTileIso ψ).symm
      (mem_triNonIsolatedComponents_iff_nontrivial.mp S.2)⟩
  left_inv S := Subtype.ext ((H.triSlideTileIso ψ).connectedComponentEquiv.symm_apply_apply S.1)
  right_inv S := Subtype.ext ((H.triSlideTileIso ψ).connectedComponentEquiv.apply_symm_apply S.1)

private lemma card_compl_range_eq {G : SimpleGraph V} [Fintype V] [Fintype T]
    (hcard : Fintype.card V = Fintype.card T + 2)
    (α : {v : V // G.IsTightCorner v} ↪ T) :
    Nat.card {t : T // t ∉ Set.range α} =
      Nat.card {v : V // ¬ G.IsTightCorner v} - 2 := by
  classical
  have hV : Fintype.card {v : V // G.IsTightCorner v} +
      Fintype.card {v : V // ¬ G.IsTightCorner v} = Fintype.card V := by
    have := Fintype.card_subtype_compl (fun v : V ↦ G.IsTightCorner v)
    have hle : Fintype.card {v : V // G.IsTightCorner v} ≤ Fintype.card V :=
      Fintype.card_subtype_le _
    omega
  have hT : Fintype.card {t : T // t ∉ Set.range α} =
      Fintype.card T - Fintype.card {t : T // t ∈ Set.range α} :=
    Fintype.card_subtype_compl (fun t : T ↦ t ∈ Set.range α)
  have h_eq : Fintype.card {t : T // t ∈ Set.range α} =
      Fintype.card {v : V // G.IsTightCorner v} :=
    Fintype.card_congr (Equiv.ofInjective α α.injective).symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hT, h_eq]
  omega

/-- Product equivalence between non-isolated two-hole components of `G` and pairs of tight-corner
tile assignments and non-isolated two-hole components of `G.trimmedGraph` with tile type `T_tr`. -/
noncomputable def triNonIsolatedComponentsEquivTrimmed {G : SimpleGraph V} [Fintype V] [Fintype T]
    [Fintype T_tr] (hcard : Fintype.card V = Fintype.card T + 2)
    (hcard_tr : Nat.card {v : V // ¬ G.IsTightCorner v} = Fintype.card T_tr + 2)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    G.triNonIsolatedComponents T ≃
      ({v : V // G.IsTightCorner v} ↪ T) × G.trimmedGraph.triNonIsolatedComponents T_tr :=
  (triNonIsolatedComponentsEquivTrimmedSigma hcard hind htri).trans
    ((Equiv.sigmaCongrRight fun α ↦ by
      classical
      have hcard_eq : Fintype.card {t : T // t ∉ Set.range α} = Fintype.card T_tr := by
        rw [← Nat.card_eq_fintype_card, card_compl_range_eq hcard α, hcard_tr]; omega
      exact triNonIsolatedComponentsEquivOfTileEquiv
        (Classical.choice (Fintype.card_eq.mp hcard_eq))).trans
      (Equiv.sigmaEquivProd _ _))

/-- Sigma-type equivalence onto `Fin (Fintype.card T - k)` for non-isolated two-hole components
via tight-corner trimming. -/
noncomputable def triNonIsolatedComponentsEquivTrimmedFin {G : SimpleGraph V} [Fintype V]
    [Fintype T] {k : ℕ} (hcard : Fintype.card V = Fintype.card T + 2)
    (hk : Nat.card {v : V // G.IsTightCorner v} = k)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    G.triNonIsolatedComponents T ≃
      Σ _ : ({v : V // G.IsTightCorner v} ↪ T),
        G.trimmedGraph.triNonIsolatedComponents (Fin (Fintype.card T - k)) :=
  (triNonIsolatedComponentsEquivTrimmedSigma hcard hind htri).trans
    (Equiv.sigmaCongrRight fun α ↦ by
      classical
      have hcard_eq : Fintype.card {t : T // t ∉ Set.range α} =
          Fintype.card (Fin (Fintype.card T - k)) := by
        rw [Fintype.card_subtype_compl (fun t : T ↦ t ∈ Set.range α), Fintype.card_fin]
        have h_eq : Fintype.card {t : T // t ∈ Set.range α} = k := by
          rw [Fintype.card_congr (Equiv.ofInjective α α.injective).symm,
            ← Nat.card_eq_fintype_card, hk]
        rw [h_eq]
      exact triNonIsolatedComponentsEquivOfTileEquiv
        (Classical.choice (Fintype.card_eq.mp hcard_eq)))

/-- **Trimmed-Board Component Counting Formula**: under independence of tight corners and
triangle-supported tight-corner neighborhoods in `G.trimmedGraph`, the number of non-isolated
two-hole components equals `k! * choose (|V| - 2) k * |C_noniso(G^tr, T_tr)|`. -/
theorem card_triNonIsolatedComponents_eq_of_tightCorners
    {G : SimpleGraph V} [Fintype V] [Fintype T] [Fintype T_tr] {k : ℕ}
    (hcard : Fintype.card V = Fintype.card T + 2)
    (hk : Nat.card {v : V // G.IsTightCorner v} = k)
    (hcard_tr : Nat.card {v : V // ¬ G.IsTightCorner v} = Fintype.card T_tr + 2)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    Nat.card (G.triNonIsolatedComponents T) =
      Nat.factorial k * Nat.choose (Fintype.card V - 2) k *
        Nat.card (G.trimmedGraph.triNonIsolatedComponents T_tr) := by
  classical
  rw [Nat.card_congr (triNonIsolatedComponentsEquivTrimmed hcard hcard_tr hind htri), Nat.card_prod]
  have hk_fin : Fintype.card {v : V // G.IsTightCorner v} = k := by
    rw [← Nat.card_eq_fintype_card, hk]
  have hT_fin : Fintype.card T = Fintype.card V - 2 := by omega
  have hemb : Nat.card ({v : V // G.IsTightCorner v} ↪ T) =
      Nat.factorial k * Nat.choose (Fintype.card V - 2) k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hk_fin, hT_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [hemb]

/-- Finset-cardinality specialization of
`SimpleGraph.card_triNonIsolatedComponents_eq_of_tightCorners` for finite graphs with decidable
equality and adjacency. -/
theorem card_triNonIsolatedComponents_eq_of_tightCorners_card
    {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    [Fintype T] [Fintype T_tr] {k : ℕ}
    (hcard : Fintype.card V = Fintype.card T + 2)
    (hk : G.tightCorners.card = k)
    (hcard_tr : Fintype.card {v : V // ¬ G.IsTightCorner v} = Fintype.card T_tr + 2)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    Nat.card (G.triNonIsolatedComponents T) =
      Nat.factorial k * Nat.choose (Fintype.card V - 2) k *
        Nat.card (G.trimmedGraph.triNonIsolatedComponents T_tr) :=
  card_triNonIsolatedComponents_eq_of_tightCorners hcard
    ((natCard_tightCornerSubtype_eq_card_tightCorners G).trans hk)
    ((Nat.card_eq_fintype_card).trans hcard_tr) hind htri

/-- Trimmed-board component counting formula in terms of `Fin (Fintype.card T - k)`. -/
theorem card_triNonIsolatedComponents_eq_of_tightCorners_fin
    {G : SimpleGraph V} [Fintype V] [Fintype T] {k : ℕ}
    (hcard : Fintype.card V = Fintype.card T + 2)
    (hk : Nat.card {v : V // G.IsTightCorner v} = k)
    (hind : ∀ v₁ v₂ : V, G.IsTightCorner v₁ → G.IsTightCorner v₂ → ¬ G.Adj v₁ v₂)
    (htri : ∀ v n₁ n₂ : V, G.IsTightCorner v → n₁ ≠ n₂ → G.neighborSet v = {n₁, n₂} →
      ∃ z : V, ¬ G.IsTightCorner z ∧ G.Adj n₁ z ∧ G.Adj n₂ z) :
    Nat.card (G.triNonIsolatedComponents T) =
      Nat.factorial k * Nat.choose (Fintype.card V - 2) k *
        Nat.card (G.trimmedGraph.triNonIsolatedComponents (Fin (Fintype.card T - k))) := by
  classical
  rw [Nat.card_congr
    ((triNonIsolatedComponentsEquivTrimmedFin hcard hk hind htri).trans (Equiv.sigmaEquivProd _ _)),
    Nat.card_prod]
  have hk_fin : Fintype.card {v : V // G.IsTightCorner v} = k := by
    rw [← Nat.card_eq_fintype_card, hk]
  have hT_fin : Fintype.card T = Fintype.card V - 2 := by omega
  have hemb : Nat.card ({v : V // G.IsTightCorner v} ↪ T) =
      Nat.factorial k * Nat.choose (Fintype.card V - 2) k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hk_fin, hT_fin,
      Nat.descFactorial_eq_factorial_mul_choose]
  rw [hemb]

end TrimmedComponentCounting

end SimpleGraph

end
