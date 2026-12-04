module

public import PaperLib.Combinatorics.Grid.HexBoard
public import PaperLib.Combinatorics.Grid.TriangulatedGrid
public import PaperLib.Combinatorics.SlidingPuzzle.TriangularSlide
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Parity Invariants and One-Triangle Obstructions for Triangular-Slide Puzzles

This module develops weak and strong parity invariants for multi-hole triangular-slide puzzles,
proves the universal two-hole weak parity theorem on graphs admitting a homomorphism into
`SimpleGraph.triangularLatticeGraph`, establishes the one-triangle (tight-corner) obstruction under
strong parity, and specializes two-hole weak parity to `Combinatorics.Grid.hexBoardGraph` and
`Combinatorics.Grid.triangulatedGridGraph`.

## Main declarations

- `SimpleGraph.HasTriWeakParity`, `SimpleGraph.hasTriWeakParity_def`,
  `SimpleGraph.hasTriWeakParity_iff`, `SimpleGraph.hasTriWeakParity_iff_triPermAct`,
  `SimpleGraph.HasTriWeakParity.mono`, `SimpleGraph.HasTriWeakParity.of_graphIso`,
  `SimpleGraph.HasTriWeakParity.of_tileEquiv`: weak parity property for triangular-slide puzzles.
- `SimpleGraph.HasTriStrongParity`, `SimpleGraph.hasTriStrongParity_def`,
  `SimpleGraph.hasTriStrongParity_iff`, `SimpleGraph.hasTriStrongParity_of_weak_of_card_eq_two`,
  `SimpleGraph.HasTriStrongParity.of_graphIso`, `SimpleGraph.HasTriStrongParity.of_tileEquiv`,
  `SimpleGraph.hasTriStrongParity_iff_holeReachable_and_alt`,
  `SimpleGraph.HasTriStrongParity.reach_iff_of_range_eq`: strong parity property, equivalence with
  hole-reachability plus alternating-group transitivity, and solvability criterion.
- `SimpleGraph.hasTriWeakParity_of_hom_triangularLattice`: universal two-hole weak parity on
  graphs admitting a homomorphism into `SimpleGraph.triangularLatticeGraph`.
- `SimpleGraph.oneTriangle_invariant`, `SimpleGraph.exists_two_triangles_of_hasTriStrongParity`:
  one-triangle tile-trapping invariant and necessity of at least two triangles per vertex for
  two-hole strong parity when $|V| \ge 5$.
- `Combinatorics.Grid.hexBoard_hasTriWeakParity`,
  `Combinatorics.Grid.hexBoard_hasTriWeakParity_fin`,
  `Combinatorics.Grid.triangulatedGridGraph_hasTriWeakParity`: two-hole weak parity on finite
  hexagonal boards and triangulated grids.
-/

public section

namespace SimpleGraph

/-! ### 1. Weak and Strong Parity Properties -/

section WeakAndStrongParity

variable {V W T T' : Type*}

/-- A triangular-slide puzzle on `G` with finite tile set `T` has the **weak parity property** if
every reachable pair of non-isolated configurations sharing the same occupied vertex set differs by
an even tile permutation in `alternatingGroup T`. -/
def HasTriWeakParity (G : SimpleGraph V) (T : Type*) [Fintype T] [DecidableEq T] : Prop :=
  ∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.TriSlideReachable C₁ C₂ →
    ∀ hr : Set.range C₁ = Set.range C₂, triPermBetween hr ∈ alternatingGroup T

lemma hasTriWeakParity_def (G : SimpleGraph V) (T : Type*) [Fintype T] [DecidableEq T] :
    G.HasTriWeakParity T =
      (∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.TriSlideReachable C₁ C₂ →
        ∀ hr : Set.range C₁ = Set.range C₂, triPermBetween hr ∈ alternatingGroup T) := by
  unfold HasTriWeakParity; rfl

@[simp, grind =] lemma hasTriWeakParity_iff {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] :
    G.HasTriWeakParity T ↔
      ∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.TriSlideReachable C₁ C₂ →
        ∀ hr : Set.range C₁ = Set.range C₂, triPermBetween hr ∈ alternatingGroup T := by
  unfold HasTriWeakParity; rfl

/-- Characterization of `SimpleGraph.HasTriWeakParity` via the tile-permutation action
`SimpleGraph.triPermAct`: any permutation reachable from a non-isolated configuration is even. -/
theorem hasTriWeakParity_iff_triPermAct {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] :
    G.HasTriWeakParity T ↔
      ∀ C : T ↪ V, G.IsTriNonIsolated C → ∀ σ : Equiv.Perm T,
        G.TriSlideReachable C (triPermAct σ C) → σ ∈ alternatingGroup T := by
  refine ⟨fun h C hC σ hreach ↦ ?_, fun h C₁ C₂ hC₁ hreach hr ↦ ?_⟩
  · have hr : Set.range C = Set.range (triPermAct σ C) := (range_triPermAct σ C).symm
    rw [eq_triPermBetween_of_triPermAct_eq hr rfl]
    exact h C (triPermAct σ C) hC hreach hr
  · have hreach' : G.TriSlideReachable C₁ (triPermAct (triPermBetween hr) C₁) := by
      rwa [triPermAct_triPermBetween hr]
    exact h C₁ hC₁ (triPermBetween hr) hreach'

/-- Weak parity descends from a supergraph `H` to any spanning subgraph `G ≤ H`. -/
theorem HasTriWeakParity.mono {G H : SimpleGraph V} {T : Type*} [Fintype T] [DecidableEq T]
    (hGH : G ≤ H) (h : H.HasTriWeakParity T) : G.HasTriWeakParity T := by
  intro C₁ C₂ hC₁ hreach hr
  obtain ⟨C', hstep⟩ := isTriNonIsolated_iff.mp hC₁
  exact h C₁ C₂ (isTriNonIsolated_iff.mpr ⟨C', hstep.mono hGH⟩) (hreach.mono hGH) hr

/-- Graph isomorphisms preserve `SimpleGraph.HasTriWeakParity`. -/
theorem HasTriWeakParity.of_graphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {T : Type*} [Fintype T] [DecidableEq T] (h : G.HasTriWeakParity T) :
    H.HasTriWeakParity T := by
  rw [hasTriWeakParity_iff_triPermAct] at h ⊢
  intro C hC σ hreach
  let D : T ↪ V := C.trans φ.symm.toEquiv.toEmbedding
  have hD : G.IsTriNonIsolated D := by
    obtain ⟨C', hstep⟩ := isTriNonIsolated_iff.mp hC
    exact isTriNonIsolated_iff.mpr ⟨C'.trans φ.symm.toEquiv.toEmbedding,
      hstep.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj⟩
  have hact : (triPermAct σ C).trans φ.symm.toEquiv.toEmbedding = triPermAct σ D := by
    ext t; simp [D, triPermAct_apply]
  have hreachD : G.TriSlideReachable D (triPermAct σ D) := by
    rw [← hact]
    exact hreach.map_equiv φ.symm.toEquiv fun _ _ hadj ↦ φ.symm.map_adj_iff.mpr hadj
  exact h D hD σ hreachD

/-- Tile-label bijections preserve `SimpleGraph.HasTriWeakParity`. -/
theorem HasTriWeakParity.of_tileEquiv {G : SimpleGraph V} {T T' : Type*}
    [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] (ψ : T ≃ T')
    (h : G.HasTriWeakParity T) : G.HasTriWeakParity T' := by
  rw [hasTriWeakParity_iff_triPermAct] at h ⊢
  intro C hC σ hreach
  let D : T ↪ V := ψ.toEmbedding.trans C
  have hD : G.IsTriNonIsolated D := by
    obtain ⟨C', hstep⟩ := isTriNonIsolated_iff.mp hC
    exact isTriNonIsolated_iff.mpr ⟨_, (isTriSlideStep_precomp_equiv_iff ψ).mpr hstep⟩
  let τ : Equiv.Perm T := (ψ.trans σ).trans ψ.symm
  have hact : ψ.toEmbedding.trans (triPermAct σ C) = triPermAct τ D := by
    ext t
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, triPermAct_apply, D]
    have hτ : τ.symm t = ψ.symm (σ.symm (ψ t)) := rfl
    rw [hτ, ψ.apply_symm_apply]
  have hreachD : G.TriSlideReachable D (triPermAct τ D) := by
    rw [triSlideReachable_iff] at hreach ⊢
    have hiso := ((G.triSlideTileIso ψ).symm.reachable_iff).mpr hreach
    simpa [triSlideTileIso_symm_apply, D, hact] using hiso
  have hmem : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp (h D hD τ hreachD)
  rw [Equiv.Perm.sign_trans_trans_symm] at hmem
  exact Equiv.Perm.mem_alternatingGroup.mpr hmem

/-- A triangular-slide puzzle on `G` with finite tile set `T` has the **strong parity property**
if it has weak parity and admits exactly `2` non-isolated connected components. -/
def HasTriStrongParity (G : SimpleGraph V) (T : Type*) [Fintype T] [DecidableEq T] : Prop :=
  G.HasTriWeakParity T ∧ Nat.card (G.triNonIsolatedComponents T) = 2

lemma hasTriStrongParity_def (G : SimpleGraph V) (T : Type*) [Fintype T] [DecidableEq T] :
    G.HasTriStrongParity T =
      (G.HasTriWeakParity T ∧ Nat.card (G.triNonIsolatedComponents T) = 2) := by
  unfold HasTriStrongParity; rfl

@[simp, grind =] lemma hasTriStrongParity_iff {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] :
    G.HasTriStrongParity T ↔
      G.HasTriWeakParity T ∧ Nat.card (G.triNonIsolatedComponents T) = 2 := by
  unfold HasTriStrongParity; rfl

/-- Constructor for `SimpleGraph.HasTriStrongParity` from weak parity and `2` non-isolated
components. -/
theorem hasTriStrongParity_of_weak_of_card_eq_two {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (hw : G.HasTriWeakParity T)
    (hc : Nat.card (G.triNonIsolatedComponents T) = 2) : G.HasTriStrongParity T :=
  ⟨hw, hc⟩

private lemma natCard_triNonIsolatedComponents_eq_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    {T T' : Type*} (Φ : G.triSlidePuzzleGraph T ≃g H.triSlidePuzzleGraph T') :
    Nat.card (G.triNonIsolatedComponents T) = Nat.card (H.triNonIsolatedComponents T') := by
  refine Nat.card_congr
    { toFun := fun S ↦ ⟨Φ.connectedComponentEquiv S.1, by
        rw [mem_triNonIsolatedComponents_iff_nontrivial]
        obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := mem_triNonIsolatedComponents_iff_nontrivial.mp S.2
        exact ⟨Φ C₁, ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hC₁,
          Φ C₂, ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hC₂,
          Φ.injective.ne hne⟩⟩
      invFun := fun S ↦ ⟨Φ.connectedComponentEquiv.symm S.1, by
        rw [mem_triNonIsolatedComponents_iff_nontrivial]
        obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := mem_triNonIsolatedComponents_iff_nontrivial.mp S.2
        have h1 : Φ.symm C₁ ∈ (Φ.connectedComponentEquiv.symm S.1).supp :=
          (ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := Φ)).mp
            (by simpa [Φ.apply_symm_apply] using hC₁)
        have h2 : Φ.symm C₂ ∈ (Φ.connectedComponentEquiv.symm S.1).supp :=
          (ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp (φ := Φ)).mp
            (by simpa [Φ.apply_symm_apply] using hC₂)
        exact ⟨Φ.symm C₁, h1, Φ.symm C₂, h2, Φ.symm.injective.ne hne⟩⟩
      left_inv := fun S ↦ Subtype.ext (Φ.connectedComponentEquiv.symm_apply_apply S.1)
      right_inv := fun S ↦ Subtype.ext (Φ.connectedComponentEquiv.apply_symm_apply S.1) }

/-- Graph isomorphisms preserve `SimpleGraph.HasTriStrongParity`. -/
theorem HasTriStrongParity.of_graphIso {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {T : Type*} [Fintype T] [DecidableEq T] (h : G.HasTriStrongParity T) :
    H.HasTriStrongParity T :=
  ⟨h.1.of_graphIso φ,
    (natCard_triNonIsolatedComponents_eq_of_iso (triSlideGraphIso φ T)).symm.trans h.2⟩

/-- Tile-label bijections preserve `SimpleGraph.HasTriStrongParity`. -/
theorem HasTriStrongParity.of_tileEquiv {G : SimpleGraph V} {T T' : Type*}
    [Fintype T] [DecidableEq T] [Fintype T'] [DecidableEq T'] (ψ : T ≃ T')
    (h : G.HasTriStrongParity T) : G.HasTriStrongParity T' :=
  ⟨h.1.of_tileEquiv ψ,
    (natCard_triNonIsolatedComponents_eq_of_iso (G.triSlideTileIso ψ)).symm.trans h.2⟩

private lemma eq_or_eq_of_natCard_eq_two {α : Type*} (h2 : Nat.card α = 2)
    {x y : α} (hxy : x ≠ y) (z : α) : z = x ∨ z = y := by
  classical
  have hfin : Finite α := Nat.finite_of_card_ne_zero (by omega)
  cases nonempty_fintype α
  have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
  have huniv : ({x, y} : Finset α) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [hcard, Finset.card_univ, ← Nat.card_eq_fintype_card, h2])
  have hz : z ∈ ({x, y} : Finset α) := huniv ▸ Finset.mem_univ z
  simpa [Finset.mem_insert, Finset.mem_singleton] using hz

private lemma natCard_eq_two_of_two_elems {α : Type*} {x y : α} (hxy : x ≠ y)
    (hall : ∀ z : α, z = x ∨ z = y) : Nat.card α = 2 := by
  classical
  refine (Nat.card_congr
    { toFun := fun b : Bool ↦ if b then x else y
      invFun := fun z ↦ decide (z = x)
      left_inv := by rintro (_ | _) <;> simp [hxy.symm]
      right_inv := fun z ↦ by
        rcases hall z with rfl | rfl
        · simp
        · simp [hxy.symm] }).symm.trans (by simp)

private lemma mk_ne_mk_triPermAct_of_weak {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (hweak : G.HasTriWeakParity T) {C : T ↪ V}
    (hC : G.IsTriNonIsolated C) {τ : Equiv.Perm T} (hτ : Equiv.Perm.sign τ = -1) :
    (⟨(G.triSlidePuzzleGraph T).connectedComponentMk C,
      mk_mem_triNonIsolatedComponents_iff.mpr hC⟩ : G.triNonIsolatedComponents T) ≠
    ⟨(G.triSlidePuzzleGraph T).connectedComponentMk (triPermAct τ C),
      mk_mem_triNonIsolatedComponents_iff.mpr
        (isTriNonIsolated_of_range_eq (range_triPermAct τ C).symm hC)⟩ := by
  intro hEq
  have hreach : G.TriSlideReachable C (triPermAct τ C) :=
    triSlideReachable_iff.mpr (ConnectedComponent.exact (congrArg Subtype.val hEq))
  have hmem : τ ∈ alternatingGroup T := (hasTriWeakParity_iff_triPermAct.mp hweak) C hC τ hreach
  have h1 : Equiv.Perm.sign τ = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem
  rw [hτ] at h1
  exact absurd h1 (by decide)

/-- Characterization of `SimpleGraph.HasTriStrongParity` when `2 ≤ Fintype.card T` and at least
one non-isolated configuration exists: strong parity holds iff weak parity holds, every pair of
non-isolated configurations can reach a common hole set, and `alternatingGroup T` acts within
every non-isolated component. -/
theorem hasTriStrongParity_iff_holeReachable_and_alt {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (hT : 2 ≤ Fintype.card T)
    (hnon : ∃ C₀ : T ↪ V, G.IsTriNonIsolated C₀) :
    G.HasTriStrongParity T ↔
      G.HasTriWeakParity T ∧
        (∀ C₁ C₂ : T ↪ V, G.IsTriNonIsolated C₁ → G.IsTriNonIsolated C₂ →
          ∃ C₁' : T ↪ V, G.TriSlideReachable C₁ C₁' ∧ Set.range C₁' = Set.range C₂) ∧
        (∀ C : T ↪ V, G.IsTriNonIsolated C → ∀ σ ∈ alternatingGroup T,
          G.TriSlideReachable C (triPermAct σ C)) := by
  have hnt : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne T
  let τ : Equiv.Perm T := Equiv.swap a b
  have hτ : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  constructor
  · rintro ⟨hweak, hcard2⟩
    refine ⟨hweak, fun C₁ C₂ hC₁ hC₂ ↦ ?_, fun C hC σ hσ ↦ ?_⟩
    · have hne := mk_ne_mk_triPermAct_of_weak hweak hC₁ hτ
      rcases eq_or_eq_of_natCard_eq_two hcard2 hne
        ⟨(G.triSlidePuzzleGraph T).connectedComponentMk C₂,
          mk_mem_triNonIsolatedComponents_iff.mpr hC₂⟩ with h1 | h2
      · exact ⟨C₂, triSlideReachable_iff.mpr
          (ConnectedComponent.exact (congrArg Subtype.val h1).symm), rfl⟩
      · have hr : G.TriSlideReachable (triPermAct τ C₁) C₂ :=
          triSlideReachable_iff.mpr (ConnectedComponent.exact (congrArg Subtype.val h2).symm)
        have hact : triPermAct τ (triPermAct τ⁻¹ C₂) = C₂ := by
          rw [← triPermAct_mul, mul_inv_cancel, triPermAct_one]
        rw [← hact, triSlideReachable_triPermAct_iff] at hr
        exact ⟨triPermAct τ⁻¹ C₂, hr, range_triPermAct τ⁻¹ C₂⟩
    · have hne := mk_ne_mk_triPermAct_of_weak hweak hC hτ
      rcases eq_or_eq_of_natCard_eq_two hcard2 hne
        ⟨(G.triSlidePuzzleGraph T).connectedComponentMk (triPermAct σ C),
          mk_mem_triNonIsolatedComponents_iff.mpr
            (isTriNonIsolated_of_range_eq (range_triPermAct σ C).symm hC)⟩ with h1 | h2
      · exact triSlideReachable_iff.mpr
          (ConnectedComponent.exact (congrArg Subtype.val h1).symm)
      · have hr : G.TriSlideReachable (triPermAct τ C) (triPermAct σ C) :=
          triSlideReachable_iff.mpr (ConnectedComponent.exact (congrArg Subtype.val h2).symm)
        have hact : triPermAct τ (triPermAct (τ⁻¹ * σ) C) = triPermAct σ C := by
          rw [← triPermAct_mul, mul_inv_cancel_left]
        rw [← hact, triSlideReachable_triPermAct_iff] at hr
        have hmem : τ⁻¹ * σ ∈ alternatingGroup T :=
          (hasTriWeakParity_iff_triPermAct.mp hweak) C hC (τ⁻¹ * σ) hr
        have h1 : Equiv.Perm.sign (τ⁻¹ * σ) = 1 := Equiv.Perm.mem_alternatingGroup.mp hmem
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hτ,
          Equiv.Perm.mem_alternatingGroup.mp hσ, mul_one] at h1
        exact absurd h1 (by decide)
  · rintro ⟨hweak, hhole, halt⟩
    refine ⟨hweak, ?_⟩
    obtain ⟨C₀, hC₀⟩ := hnon
    have hne := mk_ne_mk_triPermAct_of_weak hweak hC₀ hτ
    refine natCard_eq_two_of_two_elems hne fun S ↦ ?_
    obtain ⟨C, hCmem, hC⟩ := mem_triNonIsolatedComponents_iff.mp S.2
    obtain ⟨C', hr, hrange⟩ := hhole C C₀ hC hC₀
    have hmkC : (G.triSlidePuzzleGraph T).connectedComponentMk C = S.1 := hCmem
    have hmkC' : (G.triSlidePuzzleGraph T).connectedComponentMk C' = S.1 :=
      (ConnectedComponent.sound (triSlideReachable_iff.mp hr)).symm.trans hmkC
    let π := triPermBetween hrange.symm
    have hC'eq : triPermAct π C₀ = C' := triPermAct_triPermBetween hrange.symm
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hsign | hsign
    · have hreach := halt C₀ hC₀ π (Equiv.Perm.mem_alternatingGroup.mpr hsign)
      rw [hC'eq] at hreach
      exact Or.inl (Subtype.ext (hmkC'.symm.trans
        (ConnectedComponent.sound (triSlideReachable_iff.mp hreach.symm))))
    · let ρ := π * τ⁻¹
      have hρsign : Equiv.Perm.sign ρ = 1 := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hsign, hτ]; decide
      have hreach := halt (triPermAct τ C₀)
        (isTriNonIsolated_of_range_eq (range_triPermAct τ C₀).symm hC₀) ρ
        (Equiv.Perm.mem_alternatingGroup.mpr hρsign)
      have hact : triPermAct ρ (triPermAct τ C₀) = C' := by
        rw [← triPermAct_mul]; simp [ρ, hC'eq]
      rw [hact] at hreach
      exact Or.inr (Subtype.ext (hmkC'.symm.trans
        (ConnectedComponent.sound (triSlideReachable_iff.mp hreach.symm))))

/-- Under `SimpleGraph.HasTriStrongParity` with `2 ≤ Fintype.card T`, two configurations with
the same occupied vertex set (the first being non-isolated, hence both) are reachable iff
`SimpleGraph.triPermBetween hr` belongs to `alternatingGroup T`. -/
theorem HasTriStrongParity.reach_iff_of_range_eq {G : SimpleGraph V} {T : Type*}
    [Fintype T] [DecidableEq T] (hstrong : G.HasTriStrongParity T) (hT : 2 ≤ Fintype.card T)
    {C₁ C₂ : T ↪ V} (h₁ : G.IsTriNonIsolated C₁) (hr : Set.range C₁ = Set.range C₂) :
    G.TriSlideReachable C₁ C₂ ↔ triPermBetween hr ∈ alternatingGroup T := by
  refine ⟨fun hreach ↦ hstrong.1 C₁ C₂ h₁ hreach hr, fun halt ↦ ?_⟩
  have hchar := (hasTriStrongParity_iff_holeReachable_and_alt hT ⟨C₁, h₁⟩).mp hstrong
  simpa only [triPermAct_triPermBetween hr] using hchar.2.2 C₁ h₁ (triPermBetween hr) halt

end WeakAndStrongParity

/-! ### 2. Universal Two-Hole Weak Parity on Triangular-Lattice Subgraphs -/

section UniversalTwoHoleWeakParity

private lemma sum_coords_diff_of_hom_triangularLattice {V : Type*} {G : SimpleGraph V}
    (f : G →g triangularLatticeGraph) {u v : V} (hadj : G.Adj u v) :
    let d := ((f u).1 + (f u).2) - ((f v).1 + (f v).2)
    d = 1 ∨ d = -1 ∨ d = 2 ∨ d = -2 := by
  have hdist : Combinatorics.Grid.triangularDist ((f u).1, (f u).2) ((f v).1, (f v).2) = 1 :=
    triangularLatticeGraph_adj.mp (f.map_adj hadj)
  rw [Combinatorics.Grid.triangularDist_def, Prod.mk_sub_mk,
    Combinatorics.Grid.triangularNorm_mk] at hdist
  dsimp only
  omega

private lemma neg_one_zpow_eq_neg_of_sub_eq_one_or_neg_one {a b : ℤ}
    (h : a - b = 1 ∨ a - b = -1) : (-1 : ℤˣ) ^ a = -((-1 : ℤˣ) ^ b) := by
  rcases h with h | h
  · have ha : a = b + 1 := by omega
    rw [ha, zpow_add, zpow_one, mul_neg_one]
  · have hb : b = a + 1 := by omega
    rw [hb, zpow_add, zpow_one, mul_neg_one, neg_neg]

private lemma neg_one_zpow_eq_of_sub_eq_two_or_neg_two {a b : ℤ}
    (h : a - b = 2 ∨ a - b = -2) : (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ b := by
  have h2 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
  rcases h with h | h
  · have ha : a = b + 2 := by omega
    rw [ha, zpow_add, h2, mul_one]
  · have hb : b = a + 2 := by omega
    rw [hb, zpow_add, h2, mul_one]

private lemma hole_pair_of_two_distinct_holes {V T : Type*} [Fintype V]
    [Fintype T] (hcard : Fintype.card V = Fintype.card T + 2) (C : T ↪ V)
    {u v : V} (huv : u ≠ v) (hu : u ∉ Set.range C) (hv : v ∉ Set.range C) :
    ∀ x : V, x ∉ Set.range C ↔ x = u ∨ x = v := by
  classical
  let img : Finset V := Finset.univ.image C
  let holes : Finset V := Finset.univ \ img
  have himg_card : img.card = Fintype.card T :=
    (Finset.card_image_of_injective Finset.univ C.injective).trans Finset.card_univ
  have hsum : holes.card + img.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint (disjoint_sdiff_self_left : Disjoint holes img),
      Finset.sdiff_union_of_subset (Finset.subset_univ img), Finset.card_univ]
  have hholes_card : holes.card = 2 := by omega
  have hsub : ({u, v} : Finset V) ⊆ holes := by
    intro x hx
    simp only [holes, img, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      true_and, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact fun ⟨t, ht⟩ ↦ hu ⟨t, ht⟩
    · exact fun ⟨t, ht⟩ ↦ hv ⟨t, ht⟩
  have heq : ({u, v} : Finset V) = holes :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hholes_card])
  intro x
  have hx : x ∉ Set.range C ↔ x ∈ holes := by
    simp [holes, img, Set.mem_range]
  rw [hx, ← heq, Finset.mem_insert, Finset.mem_singleton]

private def IsOrderedHolePair {V T : Type*} (C : T ↪ V) (s : V → ℤ) (lo hi : V) : Prop :=
  lo ∉ Set.range C ∧ hi ∉ Set.range C ∧ s lo < s hi ∧
    ∀ x : V, x ∉ Set.range C ↔ x = lo ∨ x = hi

private lemma isOrderedHolePair_unique {V T : Type*} {C : T ↪ V} {s : V → ℤ}
    {lo₁ hi₁ lo₂ hi₂ : V} (h₁ : IsOrderedHolePair C s lo₁ hi₁)
    (h₂ : IsOrderedHolePair C s lo₂ hi₂) : lo₁ = lo₂ ∧ hi₁ = hi₂ := by
  have hlt₂ := h₂.2.2.1
  rcases (h₁.2.2.2 lo₂).mp h₂.1 with hlo | hlo
  · rcases (h₁.2.2.2 hi₂).mp h₂.2.1 with hhi | hhi
    · rw [hlo, hhi] at hlt₂; exact (lt_irrefl _ hlt₂).elim
    · exact ⟨hlo.symm, hhi.symm⟩
  · rcases (h₁.2.2.2 hi₂).mp h₂.2.1 with hhi | hhi
    · rw [hlo, hhi] at hlt₂; exact (lt_asymm h₁.2.2.1 hlt₂).elim
    · rw [hlo, hhi] at hlt₂; exact (lt_irrefl _ hlt₂).elim

private lemma exists_isOrderedHolePair {V T : Type*} [Fintype V] [Fintype T]
    {G : SimpleGraph V} (hcard : Fintype.card V = Fintype.card T + 2) {s : V → ℤ}
    (hs : ∀ {u v : V}, G.Adj u v → s u ≠ s v) {C : T ↪ V} (hC : G.IsTriNonIsolated C) :
    ∃ lo hi : V, IsOrderedHolePair C s lo hi := by
  obtain ⟨_, u, w, _, _, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hC
  rcases lt_or_gt_of_ne (hs huw) with hlt | hgt
  · exact ⟨u, w, hu, hw, hlt, hole_pair_of_two_distinct_holes hcard C huw.ne hu hw⟩
  · exact ⟨w, u, hw, hu, hgt, hole_pair_of_two_distinct_holes hcard C huw.ne.symm hw hu⟩

private noncomputable def holeExtEquiv {V T : Type*} (C : T ↪ V) {s : V → ℤ} {lo hi : V}
    (ho : IsOrderedHolePair C s lo hi) : T ⊕ Bool ≃ V :=
  Equiv.ofBijective
    (fun x ↦ match x with
      | Sum.inl t => C t
      | Sum.inr false => lo
      | Sum.inr true => hi)
    ⟨by
      have hlohi : lo ≠ hi := fun h ↦ lt_irrefl (s lo) (h ▸ ho.2.2.1)
      rintro (t₁ | (_ | _)) (t₂ | (_ | _)) h <;> simp only at h
      · exact congrArg Sum.inl (C.injective h)
      · exact (ho.1 ⟨t₁, h⟩).elim
      · exact (ho.2.1 ⟨t₁, h⟩).elim
      · exact (ho.1 ⟨t₂, h.symm⟩).elim
      · rfl
      · exact (hlohi h).elim
      · exact (ho.2.1 ⟨t₂, h.symm⟩).elim
      · exact (hlohi h.symm).elim
      · rfl,
    by
      classical
      intro x
      by_cases hx : ∃ t : T, C t = x
      · obtain ⟨t, rfl⟩ := hx; exact ⟨Sum.inl t, rfl⟩
      · rcases (ho.2.2.2 x).mp (fun ⟨t, ht⟩ ↦ hx ⟨t, ht⟩) with rfl | rfl
        · exact ⟨Sum.inr false, rfl⟩
        · exact ⟨Sum.inr true, rfl⟩⟩

private lemma holeExtEquiv_inl {V T : Type*} (C : T ↪ V) {s : V → ℤ} {lo hi : V}
    (ho : IsOrderedHolePair C s lo hi) (t : T) : holeExtEquiv C ho (Sum.inl t) = C t := rfl

private lemma holeExtEquiv_false {V T : Type*} (C : T ↪ V) {s : V → ℤ} {lo hi : V}
    (ho : IsOrderedHolePair C s lo hi) : holeExtEquiv C ho (Sum.inr false) = lo := rfl

private lemma holeExtEquiv_true {V T : Type*} (C : T ↪ V) {s : V → ℤ} {lo hi : V}
    (ho : IsOrderedHolePair C s lo hi) : holeExtEquiv C ho (Sum.inr true) = hi := rfl

private lemma holeExtEquiv_step_swap {V T : Type*} [DecidableEq V] {C C' : T ↪ V}
    {s : V → ℤ} {lo hi lo' hi' : V} (ho : IsOrderedHolePair C s lo hi)
    (ho' : IsOrderedHolePair C' s lo' hi') {a : T} {u w : V} (huw : u ≠ w)
    (hu : u ∉ Set.range C) (hw : w ∉ Set.range C) (hC'a : C' a = u)
    (hC'rest : ∀ t : T, t ≠ a → C' t = C t) (hcov : ∀ x : V, x ∉ Set.range C → x = u ∨ x = w)
    (h1 : (holeExtEquiv C' ho') ((holeExtEquiv C ho).symm u) = C a)
    (h2 : (holeExtEquiv C' ho') ((holeExtEquiv C ho).symm w) = w) :
    (holeExtEquiv C ho).symm.trans (holeExtEquiv C' ho') = Equiv.swap (C a) u := by
  ext y
  rw [Equiv.trans_apply]
  by_cases hy : ∃ t : T, C t = y
  · obtain ⟨t, rfl⟩ := hy
    have he : (holeExtEquiv C ho).symm (C t) = Sum.inl t :=
      (holeExtEquiv C ho).symm_apply_eq.mpr rfl
    rw [he, holeExtEquiv_inl]
    by_cases hta : t = a
    · subst hta; rw [hC'a, Equiv.swap_apply_left]
    · rw [hC'rest t hta, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hta (C.injective h))
        (fun h ↦ hu ⟨t, h⟩)]
  · rcases hcov y (fun ⟨t, ht⟩ ↦ hy ⟨t, ht⟩) with rfl | rfl
    · rw [h1, Equiv.swap_apply_right]
    · rw [h2, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw ⟨a, h.symm⟩) huw.symm]

private lemma holeExtEquiv_step_threeCycle {V T : Type*} [DecidableEq V] {C C' : T ↪ V}
    {s : V → ℤ} {lo hi lo' hi' : V} (ho : IsOrderedHolePair C s lo hi)
    (ho' : IsOrderedHolePair C' s lo' hi') {a : T} {u w : V} (huw : u ≠ w)
    (hu : u ∉ Set.range C) (hw : w ∉ Set.range C) (hC'a : C' a = u)
    (hC'rest : ∀ t : T, t ≠ a → C' t = C t) (hcov : ∀ x : V, x ∉ Set.range C → x = u ∨ x = w)
    (h1 : (holeExtEquiv C' ho') ((holeExtEquiv C ho).symm u) = w)
    (h2 : (holeExtEquiv C' ho') ((holeExtEquiv C ho).symm w) = C a) :
    (holeExtEquiv C ho).symm.trans (holeExtEquiv C' ho') =
      Equiv.swap (C a) u * Equiv.swap w u := by
  ext y
  rw [Equiv.trans_apply, Equiv.Perm.mul_apply]
  by_cases hy : ∃ t : T, C t = y
  · obtain ⟨t, rfl⟩ := hy
    have he : (holeExtEquiv C ho).symm (C t) = Sum.inl t :=
      (holeExtEquiv C ho).symm_apply_eq.mpr rfl
    rw [he, holeExtEquiv_inl]
    by_cases hta : t = a
    · rw [hta, hC'a, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw ⟨a, h⟩) (fun h ↦ hu ⟨a, h⟩),
        Equiv.swap_apply_left]
    · rw [hC'rest t hta,
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw ⟨t, h⟩) (fun h ↦ hu ⟨t, h⟩),
        Equiv.swap_apply_of_ne_of_ne (fun h ↦ hta (C.injective h)) (fun h ↦ hu ⟨t, h⟩)]
  · rcases hcov y (fun ⟨t, ht⟩ ↦ hy ⟨t, ht⟩) with rfl | rfl
    · rw [h1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (fun h ↦ hw ⟨a, h.symm⟩)
        huw.symm]
    · rw [h2, Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma ordered_eq_of_lt {V T : Type*} {C : T ↪ V} {s : V → ℤ} {lo hi x y : V}
    (ho : IsOrderedHolePair C s lo hi) (hx : x ∉ Set.range C) (hy : y ∉ Set.range C)
    (hxy : s x < s y) : lo = x ∧ hi = y := by
  rcases (ho.2.2.2 x).mp hx with rfl | rfl <;>
    rcases (ho.2.2.2 y).mp hy with rfl | rfl
  · exact (lt_irrefl _ hxy).elim
  · exact ⟨rfl, rfl⟩
  · exact (lt_asymm ho.2.2.1 hxy).elim
  · exact (lt_irrefl _ hxy).elim

private lemma holeExtEquiv_step_sign {V T : Type*} [Fintype V] [DecidableEq V] [Fintype T]
    {G : SimpleGraph V} (hcard : Fintype.card V = Fintype.card T + 2) {s : V → ℤ}
    (hs : ∀ {x y : V}, G.Adj x y →
      (s x - s y = 1 ∨ s x - s y = -1 ∨ s x - s y = 2 ∨ s x - s y = -2))
    {C C' : T ↪ V} (hstep : G.IsTriSlideStep C C') {lo hi lo' hi' : V}
    (ho : IsOrderedHolePair C s lo hi) (ho' : IsOrderedHolePair C' s lo' hi') :
    Equiv.Perm.sign ((holeExtEquiv C ho).symm.trans (holeExtEquiv C' ho')) *
        (-1 : ℤˣ) ^ (s lo' + s hi') =
      (-1 : ℤˣ) ^ (s lo + s hi) := by
  obtain ⟨a, u, w, hau, haw, huw, hu, hw, hC'a, hC'rest⟩ := isTriSlideStep_iff.mp hstep
  have hpu := hs hau
  have hpw := hs haw
  have huw_s := hs huw
  have hp' : C a ∉ Set.range C' := by
    rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact hau.ne (ht.symm.trans (hta ▸ hC'a))
    · exact hta (C.injective ((hC'rest t hta).symm.trans ht))
  have hw' : w ∉ Set.range C' := by
    rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact huw.ne (hC'a.symm.trans (hta ▸ ht))
    · exact hw ⟨t, (hC'rest t hta).symm.trans ht⟩
  have hcovC : ∀ x : V, x ∉ Set.range C → x = u ∨ x = w :=
    fun x hx ↦ (hole_pair_of_two_distinct_holes hcard C huw.ne hu hw x).mp hx
  have hsumC : s lo + s hi = s u + s w := by
    rcases (ho.2.2.2 u).mp hu with rfl | rfl <;>
      rcases (ho.2.2.2 w).mp hw with rfl | rfl
    · exact (huw.ne rfl).elim
    · rfl
    · exact add_comm _ _
    · exact (huw.ne rfl).elim
  have hsumC' : s lo' + s hi' = s (C a) + s w := by
    rcases (ho'.2.2.2 (C a)).mp hp' with rfl | rfl <;>
      rcases (ho'.2.2.2 w).mp hw' with rfl | rfl
    · exact (haw.ne rfl).elim
    · rfl
    · exact add_comm _ _
    · exact (haw.ne rfl).elim
  rw [hsumC, hsumC']
  have h_e_false : (holeExtEquiv C ho).symm lo = Sum.inr false :=
    (holeExtEquiv C ho).symm_apply_eq.mpr rfl
  have h_e_true : (holeExtEquiv C ho).symm hi = Sum.inr true :=
    (holeExtEquiv C ho).symm_apply_eq.mpr rfl
  rcases lt_or_gt_of_ne (by omega : s u ≠ s w) with huw_lt | huw_gt <;>
    rcases lt_or_gt_of_ne (by omega : s (C a) ≠ s w) with hpw_lt | hpw_gt
  · obtain ⟨hlo, hhi⟩ := ordered_eq_of_lt ho hu hw huw_lt
    obtain ⟨hlo', hhi'⟩ := ordered_eq_of_lt ho' hp' hw' hpw_lt
    have hu_eq : (holeExtEquiv C ho).symm u = Sum.inr false := hlo ▸ h_e_false
    have hw_eq : (holeExtEquiv C ho).symm w = Sum.inr true := hhi ▸ h_e_true
    have hperm := holeExtEquiv_step_swap ho ho' huw.ne hu hw hC'a hC'rest hcovC
      (by rw [hu_eq, holeExtEquiv_false, hlo']) (by rw [hw_eq, holeExtEquiv_true, hhi'])
    have hsub : (s (C a) + s w) - (s u + s w) = 1 ∨ (s (C a) + s w) - (s u + s w) = -1 := by
      omega
    rw [hperm, Equiv.Perm.sign_swap hau.ne, neg_one_zpow_eq_neg_of_sub_eq_one_or_neg_one hsub]
    simp
  · obtain ⟨hlo, hhi⟩ := ordered_eq_of_lt ho hu hw huw_lt
    obtain ⟨hlo', hhi'⟩ := ordered_eq_of_lt ho' hw' hp' hpw_gt
    have hu_eq : (holeExtEquiv C ho).symm u = Sum.inr false := hlo ▸ h_e_false
    have hw_eq : (holeExtEquiv C ho).symm w = Sum.inr true := hhi ▸ h_e_true
    have hperm := holeExtEquiv_step_threeCycle ho ho' huw.ne hu hw hC'a hC'rest hcovC
      (by rw [hu_eq, holeExtEquiv_false, hlo']) (by rw [hw_eq, holeExtEquiv_true, hhi'])
    have hsub : (s (C a) + s w) - (s u + s w) = 2 ∨ (s (C a) + s w) - (s u + s w) = -2 := by
      omega
    rw [hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hau.ne,
      Equiv.Perm.sign_swap huw.ne.symm, neg_one_zpow_eq_of_sub_eq_two_or_neg_two hsub]
    simp
  · obtain ⟨hlo, hhi⟩ := ordered_eq_of_lt ho hw hu huw_gt
    obtain ⟨hlo', hhi'⟩ := ordered_eq_of_lt ho' hp' hw' hpw_lt
    have hu_eq : (holeExtEquiv C ho).symm u = Sum.inr true := hhi ▸ h_e_true
    have hw_eq : (holeExtEquiv C ho).symm w = Sum.inr false := hlo ▸ h_e_false
    have hperm := holeExtEquiv_step_threeCycle ho ho' huw.ne hu hw hC'a hC'rest hcovC
      (by rw [hu_eq, holeExtEquiv_true, hhi']) (by rw [hw_eq, holeExtEquiv_false, hlo'])
    have hsub : (s (C a) + s w) - (s u + s w) = 2 ∨ (s (C a) + s w) - (s u + s w) = -2 := by
      omega
    rw [hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hau.ne,
      Equiv.Perm.sign_swap huw.ne.symm, neg_one_zpow_eq_of_sub_eq_two_or_neg_two hsub]
    simp
  · obtain ⟨hlo, hhi⟩ := ordered_eq_of_lt ho hw hu huw_gt
    obtain ⟨hlo', hhi'⟩ := ordered_eq_of_lt ho' hw' hp' hpw_gt
    have hu_eq : (holeExtEquiv C ho).symm u = Sum.inr true := hhi ▸ h_e_true
    have hw_eq : (holeExtEquiv C ho).symm w = Sum.inr false := hlo ▸ h_e_false
    have hperm := holeExtEquiv_step_swap ho ho' huw.ne hu hw hC'a hC'rest hcovC
      (by rw [hu_eq, holeExtEquiv_true, hhi']) (by rw [hw_eq, holeExtEquiv_false, hlo'])
    have hsub : (s (C a) + s w) - (s u + s w) = 1 ∨ (s (C a) + s w) - (s u + s w) = -1 := by
      omega
    rw [hperm, Equiv.Perm.sign_swap hau.ne, neg_one_zpow_eq_neg_of_sub_eq_one_or_neg_one hsub]
    simp

/-- **Universal Two-Hole Weak Parity on Triangular-Lattice Subgraphs**: any finite simple graph `G`
admitting a graph homomorphism into `SimpleGraph.triangularLatticeGraph` satisfies
`SimpleGraph.HasTriWeakParity` whenever `Fintype.card V = Fintype.card T + 2`. -/
theorem hasTriWeakParity_of_hom_triangularLattice {V T : Type*} [Fintype V] [Fintype T]
    [DecidableEq T] {G : SimpleGraph V} (f : G →g triangularLatticeGraph)
    (hcard : Fintype.card V = Fintype.card T + 2) : G.HasTriWeakParity T := by
  classical
  intro C₁ C₂ hC₁ hreach hrange
  let s : V → ℤ := fun v ↦ (f v).1 + (f v).2
  have hs : ∀ {x y : V}, G.Adj x y →
      (s x - s y = 1 ∨ s x - s y = -1 ∨ s x - s y = 2 ∨ s x - s y = -2) :=
    fun {_ _} hadj ↦ sum_coords_diff_of_hom_triangularLattice f hadj
  have hs_ne : ∀ {x y : V}, G.Adj x y → s x ≠ s y := by
    intro x y hadj
    have h := hs hadj
    omega
  obtain ⟨lo₁, hi₁, ho₁⟩ := exists_isOrderedHolePair hcard hs_ne hC₁
  have hinv : ∀ {C : T ↪ V}, Relation.ReflTransGen G.IsTriSlideStep C₁ C →
      ∀ {lo hi : V} (ho : IsOrderedHolePair C s lo hi),
        Equiv.Perm.sign ((holeExtEquiv C₁ ho₁).symm.trans (holeExtEquiv C ho)) *
            (-1 : ℤˣ) ^ (s lo + s hi) =
          (-1 : ℤˣ) ^ (s lo₁ + s hi₁) := by
    intro C hr
    induction hr with
    | refl =>
      intro lo hi ho
      obtain ⟨rfl, rfl⟩ := isOrderedHolePair_unique ho₁ ho
      simp
    | @tail D E _ hstep ih =>
      intro loE hiE hoE
      have hD : G.IsTriNonIsolated D := isTriNonIsolated_iff.mpr ⟨E, hstep⟩
      obtain ⟨loD, hiD, hoD⟩ := exists_isOrderedHolePair hcard hs_ne hD
      have ihD := ih hoD
      have hstep_sign := holeExtEquiv_step_sign hcard hs hstep hoD hoE
      have hcomp : (holeExtEquiv C₁ ho₁).symm.trans (holeExtEquiv E hoE) =
          ((holeExtEquiv D hoD).symm.trans (holeExtEquiv E hoE)) *
            ((holeExtEquiv C₁ ho₁).symm.trans (holeExtEquiv D hoD)) := by
        ext x; simp [Equiv.Perm.mul_apply]
      rw [hcomp, Equiv.Perm.sign_mul, mul_assoc, mul_left_comm, hstep_sign, ihD]
  have ho₂ : IsOrderedHolePair C₂ s lo₁ hi₁ :=
    ⟨hrange ▸ ho₁.1, hrange ▸ ho₁.2.1, ho₁.2.2.1, fun x ↦ hrange ▸ ho₁.2.2.2 x⟩
  have hEq := hinv (triSlideReachable_iff_reflTransGen.mp hreach) ho₂
  have hsign1 : Equiv.Perm.sign ((holeExtEquiv C₁ ho₁).symm.trans (holeExtEquiv C₂ ho₂)) = 1 :=
    mul_right_cancel (b := (-1 : ℤˣ) ^ (s lo₁ + s hi₁)) (by simpa using hEq)
  let σ : Equiv.Perm T := triPermBetween hrange
  have hperm_eq : (holeExtEquiv C₁ ho₁).symm.trans (holeExtEquiv C₂ ho₂) =
      (holeExtEquiv C₁ ho₁).permCongr (Equiv.sumCongr σ⁻¹ (1 : Equiv.Perm Bool)) := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := (holeExtEquiv C₁ ho₁).surjective y
    rw [Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases x with t | (_ | _)
    · simp only [holeExtEquiv_inl, Equiv.sumCongr_apply, Sum.map_inl]
      exact (apply_symm_triPermBetween hrange t).symm
    · rfl
    · rfl
  rw [hperm_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one,
    mul_one, Equiv.Perm.sign_inv] at hsign1
  exact Equiv.Perm.mem_alternatingGroup.mpr hsign1

end UniversalTwoHoleWeakParity

/-! ### 3. One-Triangle Obstruction -/

section OneTriangleObstruction

private lemma step_old_and_pivot_notMem_range {V T : Type*} {G : SimpleGraph V} {C C' : T ↪ V}
    {a : T} {u w : V} (hau : G.Adj (C a) u) (huw : G.Adj u w) (hw : w ∉ Set.range C)
    (hC'a : C' a = u) (hC'rest : ∀ t : T, t ≠ a → C' t = C t) :
    C a ∉ Set.range C' ∧ w ∉ Set.range C' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact hau.ne (ht.symm.trans (hta ▸ hC'a))
    · exact hta (C.injective ((hC'rest t hta).symm.trans ht))
  · rintro ⟨t, ht⟩
    by_cases hta : t = a
    · exact huw.ne (hC'a.symm.trans (hta ▸ ht))
    · exact hw ⟨t, (hC'rest t hta).symm.trans ht⟩

/-- **One-Triangle / Tight-Corner Invariant**: if `Fintype.card V = Fintype.card T + 2` and a
vertex `v : V` belongs to at most one triangle of `G`, then a tile `a` initially at `v` can never
escape `{v}` together with its two triangle neighbors; in particular, every reachable
configuration satisfies `C' a = v ∨ v ∉ Set.range C'`. -/
theorem oneTriangle_invariant {V T : Type*} [Fintype V] [Fintype T] {G : SimpleGraph V}
    (hcard : Fintype.card V = Fintype.card T + 2) {v : V}
    (huniq : ∀ a₁ b₁ a₂ b₂ : V, G.Adj v a₁ → G.Adj v b₁ → G.Adj a₁ b₁ →
      G.Adj v a₂ → G.Adj v b₂ → G.Adj a₂ b₂ → ({a₁, b₁} : Set V) = {a₂, b₂})
    {C C' : T ↪ V} {a : T} (hCa : C a = v) (hreach : G.TriSlideReachable C C') :
    C' a = v ∨ v ∉ Set.range C' := by
  classical
  let P (D : T ↪ V) : Prop :=
    D a = v ∨
      (v ∉ Set.range D ∧ ∃ w : V, G.Adj v (D a) ∧ G.Adj v w ∧ G.Adj (D a) w ∧
        ∀ x : V, x ∉ Set.range D → x = v ∨ x = w)
  have hstep_pres : ∀ {D D' : T ↪ V}, P D → G.IsTriSlideStep D D' → P D' := by
    intro D D' hPD hstep
    obtain ⟨t, u, w, htu, htw, huw, hu, hw, hD't, hD'rest⟩ := isTriSlideStep_iff.mp hstep
    obtain ⟨hDt', hw'⟩ := step_old_and_pivot_notMem_range htu huw hw hD't hD'rest
    have hcovD := hole_pair_of_two_distinct_holes hcard D huw.ne hu hw
    have hcovD' := hole_pair_of_two_distinct_holes hcard D' htw.ne hDt' hw'
    rcases hPD with hDa | ⟨hvD, w₀, hvDa, hvw₀, hDaw₀, hcov₀⟩
    · by_cases hta : t = a
      · subst hta
        rw [hDa] at htu htw hDt' hcovD'
        exact Or.inr ⟨hDt', w, hD't.symm ▸ htu, htw, hD't.symm ▸ huw,
          fun x hx ↦ (hcovD' x).mp hx⟩
      · exact Or.inl ((hD'rest a (Ne.symm hta)).trans hDa)
    · rcases (hcovD v).mp hvD with hvu | hvw
      · subst hvu
        have hw_eq : w = w₀ := (hcov₀ w hw).resolve_left huw.ne.symm
        have hset : ({D t, w₀} : Set V) = {D a, w₀} :=
          huniq (D t) w₀ (D a) w₀ htu.symm (hw_eq ▸ huw) (hw_eq ▸ htw) hvDa hvw₀ hDaw₀
        have hDt_mem : D t ∈ ({D a, w₀} : Set V) := hset ▸ (by simp)
        have hDt_eq : D t = D a := by
          rcases hDt_mem with h | h
          · exact h
          · exact ((hw_eq ▸ htw).ne h).elim
        have hta : t = a := D.injective hDt_eq
        subst hta
        exact Or.inl hD't
      · subst hvw
        have hu_eq : u = w₀ := (hcov₀ u hu).resolve_left huw.ne
        have hset : ({D t, w₀} : Set V) = {D a, w₀} :=
          huniq (D t) w₀ (D a) w₀ htw.symm (hu_eq ▸ huw.symm) (hu_eq ▸ htu) hvDa hvw₀ hDaw₀
        have hDt_mem : D t ∈ ({D a, w₀} : Set V) := hset ▸ (by simp)
        have hDt_eq : D t = D a := by
          rcases hDt_mem with h | h
          · exact h
          · exact ((hu_eq ▸ htu).ne h).elim
        have hta : t = a := D.injective hDt_eq
        subst hta
        refine Or.inr ⟨hw', D t, hD't.symm ▸ huw.symm, htw.symm, hD't.symm ▸ htu.symm,
          fun x hx ↦ (hcovD' x).mp hx |>.symm⟩
  have hPC' : P C' := by
    rw [triSlideReachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact Or.inl hCa
    | tail _ hstep ih => exact hstep_pres ih hstep
  rcases hPC' with h | ⟨hv, _⟩
  · exact Or.inl h
  · exact Or.inr hv

private lemma exists_nonIsolated_at_of_nonIsolated {V T : Type*} [Fintype V]
    [Fintype T] {G : SimpleGraph V} (hcard : Fintype.card V = Fintype.card T + 2)
    {C₀ : T ↪ V} (hC₀ : G.IsTriNonIsolated C₀) (v : V) :
    ∃ (C : T ↪ V) (a : T), G.IsTriNonIsolated C ∧ C a = v := by
  classical
  by_cases hv : ∃ a : T, C₀ a = v
  · obtain ⟨a, ha⟩ := hv; exact ⟨C₀, a, hC₀, ha⟩
  · obtain ⟨t₀, u, w, htu, htw, huw, hu, hw⟩ := isTriNonIsolated_iff_exists_triangle.mp hC₀
    have hstep_to : ∀ {z w' : V}, G.Adj (C₀ t₀) z → G.Adj (C₀ t₀) w' → G.Adj z w' →
        z ∉ Set.range C₀ → w' ∉ Set.range C₀ →
        ∃ C : T ↪ V, G.IsTriSlideStep C₀ C ∧ C t₀ = z := by
      intro z w' htz htw' hzw' hz hw'
      let C : T ↪ V :=
        { toFun t := if t = t₀ then z else C₀ t
          inj' t₁ t₂ h := by
            by_cases h₁ : t₁ = t₀ <;> by_cases h₂ : t₂ = t₀ <;>
              simp only [h₁, h₂, ↓reduceIte] at h
            exacts [h₁.trans h₂.symm, (hz ⟨t₂, h.symm⟩).elim, (hz ⟨t₁, h⟩).elim,
              C₀.injective h] }
      refine ⟨C, isTriSlideStep_iff.mpr ⟨t₀, z, w', htz, htw', hzw', hz, hw', ?_, ?_⟩, ?_⟩
      · change (if t₀ = t₀ then z else C₀ t₀) = z; simp
      · intro t ht; change (if t = t₀ then z else C₀ t) = C₀ t; simp [ht]
      · change (if t₀ = t₀ then z else C₀ t₀) = z; simp
    rcases (hole_pair_of_two_distinct_holes hcard C₀ huw.ne hu hw v).mp
        (fun ⟨a, ha⟩ ↦ hv ⟨a, ha⟩) with rfl | rfl
    · obtain ⟨C, hstep, hCt⟩ := hstep_to htu htw huw hu hw
      exact ⟨C, t₀, isTriNonIsolated_iff.mpr ⟨C₀, hstep.symm⟩, hCt⟩
    · obtain ⟨C, hstep, hCt⟩ := hstep_to htw htu huw.symm hw hu
      exact ⟨C, t₀, isTriNonIsolated_iff.mpr ⟨C₀, hstep.symm⟩, hCt⟩

/-- If `5 ≤ Fintype.card V`, `Fintype.card V = Fintype.card T + 2`, and `G` has two-hole strong
parity, then every vertex `v : V` belongs to at least two distinct triangles of `G`. -/
theorem exists_two_triangles_of_hasTriStrongParity {V T : Type*} [Fintype V] [Fintype T]
    [DecidableEq T] {G : SimpleGraph V} (hV : 5 ≤ Fintype.card V)
    (hcard : Fintype.card V = Fintype.card T + 2) (hstrong : G.HasTriStrongParity T)
    (v : V) :
    ∃ a₁ b₁ a₂ b₂ : V, G.Adj v a₁ ∧ G.Adj v b₁ ∧ G.Adj a₁ b₁ ∧
      G.Adj v a₂ ∧ G.Adj v b₂ ∧ G.Adj a₂ b₂ ∧ ({a₁, b₁} : Set V) ≠ {a₂, b₂} := by
  classical
  by_contra hnot
  push Not at hnot
  have hne : Nonempty (G.triNonIsolatedComponents T) := by
    by_contra hempty
    have his : IsEmpty (G.triNonIsolatedComponents T) := not_nonempty_iff.mp hempty
    have h0 : Nat.card (G.triNonIsolatedComponents T) = 0 := Nat.card_of_isEmpty
    rw [hstrong.2] at h0
    omega
  obtain ⟨⟨S₀, hS₀⟩⟩ := hne
  obtain ⟨C₀, _, hC₀⟩ := mem_triNonIsolatedComponents_iff.mp hS₀
  obtain ⟨C, a, hC, hCa⟩ := exists_nonIsolated_at_of_nonIsolated hcard hC₀ v
  have hT3 : 3 ≤ Fintype.card T := by omega
  have hcard_erase : 2 ≤ (Finset.univ.erase a : Finset T).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  obtain ⟨b, hb, d, hd, hbd⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hda : d ≠ a := (Finset.mem_erase.mp hd).1
  let σ : Equiv.Perm T := Equiv.swap a b * Equiv.swap b d
  have hσ : σ ∈ alternatingGroup T := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hba.symm,
      Equiv.Perm.sign_swap hbd]
    decide
  have hchar := (hasTriStrongParity_iff_holeReachable_and_alt (by omega) ⟨C, hC⟩).mp hstrong
  have hreach : G.TriSlideReachable C (triPermAct σ C) := hchar.2.2 C hC σ hσ
  have hinv := oneTriangle_invariant hcard hnot hCa hreach
  rcases hinv with hCa' | hv_not
  · have hCb' : triPermAct σ C b = v := by
      have hsymm : σ.symm b = a := by
        change (Equiv.swap a b * Equiv.swap b d)⁻¹ b = a
        rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.Perm.mul_apply,
          Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hba.symm hda.symm]
      rw [triPermAct_apply, hsymm, hCa]
    exact hba.symm ((triPermAct σ C).injective (hCa'.trans hCb'.symm))
  · exact hv_not ((range_triPermAct σ C).symm ▸ ⟨a, hCa⟩)

end OneTriangleObstruction


end SimpleGraph

/-! ### 4. Weak Parity on Hexagonal Boards and Triangulated Grids -/

namespace Combinatorics.Grid

section HexBoardWeakParity

/-- **Universal Hexagonal-Board Two-Hole Weak Parity**: every finite hexagonal board
`Combinatorics.Grid.hexBoardGraph B` with `Fintype.card T + 2 = B.card` satisfies
`SimpleGraph.HasTriWeakParity`. -/
theorem hexBoard_hasTriWeakParity (B : Finset (ℤ × ℤ)) (T : Type*) [Fintype T] [DecidableEq T]
    (hcard : Fintype.card T + 2 = B.card) : (hexBoardGraph B).HasTriWeakParity T := by
  refine SimpleGraph.hasTriWeakParity_of_hom_triangularLattice
    ⟨Subtype.val, fun hadj ↦ hexBoardGraph_adj.mp hadj⟩ ?_
  rw [Fintype.card_coe, hcard]

/-- Specialization of `Combinatorics.Grid.hexBoard_hasTriWeakParity` to canonical tile set
`Fin (B.card - 2)` when `2 ≤ B.card`. -/
theorem hexBoard_hasTriWeakParity_fin {B : Finset (ℤ × ℤ)} (hB : 2 ≤ B.card) :
    (hexBoardGraph B).HasTriWeakParity (Fin (B.card - 2)) :=
  hexBoard_hasTriWeakParity B (Fin (B.card - 2)) (by rw [Fintype.card_fin]; omega)

/-- **Triangulated-Grid Two-Hole Weak Parity**: every finite $m \times n$ triangulated grid graph
`Combinatorics.Grid.triangulatedGridGraph m n` with `Fintype.card T + 2 = m * n` satisfies
`SimpleGraph.HasTriWeakParity`. -/
theorem triangulatedGridGraph_hasTriWeakParity (m n : ℕ) (T : Type*)
    [Fintype T] [DecidableEq T] (hcard : Fintype.card T + 2 = m * n) :
    (triangulatedGridGraph m n).HasTriWeakParity T := by
  refine SimpleGraph.hasTriWeakParity_of_hom_triangularLattice
    (triangulatedGridToTriZ2Embedding m n).toHom ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard]


end HexBoardWeakParity

end Combinatorics.Grid
