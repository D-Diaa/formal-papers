module

public import PaperLib.Combinatorics.Grid.Polyiamond

/-!
# Complement Connectivity, Holes, Filled Polyiamonds, and Perimeter Decomposition

This module develops the topological-combinatorial theory of holes (bounded finite components of
the complement) for finite triangular-lattice tile configurations $P \subseteq \mathrm{TriTile}$
in the planar edge-adjacency dual graph `triTileGraph`.

## Main declarations
- `Combinatorics.Grid.polyiamondComplGraph`, `Combinatorics.Grid.hexCompl_connected`,
  `Combinatorics.Grid.hexCompl_infinite`: induced subgraph on $P^c$, connectedness of
  $\mathrm{Hex}_R^c$ for every $R \in \mathbb{N}$, and infinitude of $\mathrm{Hex}_R^c$.
- `Combinatorics.Grid.polyiamondOuterRegion`,
  `Combinatorics.Grid.notMem_hexPolyiamond_mem_outerRegion`,
  `Combinatorics.Grid.mem_polyiamondOuterRegion_iff_reachable`,
  `Combinatorics.Grid.reachable_of_mem_polyiamondOuterRegion`: unique infinite outer complement
  component containing $\mathrm{Hex}_R^c$ whenever $P \subseteq \mathrm{Hex}_R$.
- `Combinatorics.Grid.polyiamondHoleTiles`, `Combinatorics.Grid.polyiamondHoleComponent`,
  `Combinatorics.Grid.polyiamondHoles`, `Combinatorics.Grid.polyiamondNumHoles`,
  `Combinatorics.Grid.isPolyiamond_of_mem_polyiamondHoles`,
  `Combinatorics.Grid.neighbor_mem_of_mem_hole`,
  `Combinatorics.Grid.pairwiseDisjoint_polyiamondHoles`,
  `Combinatorics.Grid.biUnion_polyiamondHoles`,
  `Combinatorics.Grid.card_polyiamondHoleTiles_eq_sum`: finite hole tile set, connected hole
  components, pairwise disjointness, partition identity, and boundary enclosure by $P$.
- `Combinatorics.Grid.filledPolyiamond`, `Combinatorics.Grid.card_filledPolyiamond`,
  `Combinatorics.Grid.isPolyiamond_filledPolyiamond`, `Combinatorics.Grid.polyiamondOuterBoundary`,
  `Combinatorics.Grid.polyiamondHoleBoundary`, `Combinatorics.Grid.polyiamondOuterPerimeter`,
  `Combinatorics.Grid.polyiamondHolePerimeter`,
  `Combinatorics.Grid.polyiamondPerimeter_eq_outer_add_hole`,
  `Combinatorics.Grid.polyiamondOuterPerimeter_eq_filled`,
  `Combinatorics.Grid.polyiamondHolePerimeter_eq_sum`,
  `Combinatorics.Grid.polyiamondNumHoles_map`, `Combinatorics.Grid.polyiamondOuterPerimeter_map`,
  `Combinatorics.Grid.polyiamondHolePerimeter_map`: filled configuration, outer and hole
  perimeters, perimeter additivity $p(P) = p_{\mathrm{out}}(P) + p_{\mathrm{hole}}(P)$, and
  automorphism invariance.
- `Combinatorics.Grid.polyiamondHoles_of_surrounded_isolated`,
  `Combinatorics.Grid.polyiamondNumHoles_hexPolyiamond`,
  `Combinatorics.Grid.isPolyiamond_hexPolyiamond_two_sdiff_origin`,
  `Combinatorics.Grid.polyiamondHoles_hexPolyiamond_two_sdiff_origin`: characterization of
  isolated surrounded single-tile holes, zero-hole regular hexagons, and a punctured-$2$-hexagon
  one-hole polyiamond witness.
-/

@[expose] public section

namespace Combinatorics.Grid

section ComplementConnectivity

/-- The induced dual graph on the complement `{t : TriTile // t ∉ P}` of a finite tile
configuration `P`. -/
def polyiamondComplGraph (P : Finset TriTile) : SimpleGraph {t : TriTile // t ∉ P} :=
  triTileGraph.induce ((P : Set TriTile)ᶜ)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondComplGraph`. -/
lemma polyiamondComplGraph_def (P : Finset TriTile) :
    polyiamondComplGraph P = triTileGraph.induce ((P : Set TriTile)ᶜ) := rfl

/-- Adjacency in `polyiamondComplGraph P` is inherited from `triTileGraph`. -/
@[simp] lemma polyiamondComplGraph_adj {P : Finset TriTile}
    {u v : {t : TriTile // t ∉ P}} :
    (polyiamondComplGraph P).Adj u v ↔ triTileGraph.Adj u.1 v.1 := Iff.rfl

/-- Adjacency in `polyiamondComplGraph P` is decidable. -/
instance instDecidableRelPolyiamondComplGraphAdj (P : Finset TriTile) :
    DecidableRel (polyiamondComplGraph P).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (triTileGraph.Adj u.1 v.1))

private def complHomOfSubset {P Q : Finset TriTile} (hPQ : P ⊆ Q) :
    polyiamondComplGraph Q →g polyiamondComplGraph P where
  toFun u := ⟨u.1, fun h ↦ u.2 (hPQ h)⟩
  map_rel' h := h

/-- The canonical corner tile `⟨R, R, true⟩` lies outside `hexPolyiamond R`. -/
lemma notMem_hexPolyiamond_base (R : ℕ) :
    (⟨(R : ℤ), (R : ℤ), true⟩ : TriTile) ∉ hexPolyiamond R := by
  simp [mem_hexPolyiamond]

private lemma hexCompl_reach_const_s1 (R : ℕ) {a : ℤ} (ha : (R : ℤ) ≤ a ∨ a < -(R : ℤ))
    (b₁ b₂ : ℤ) (h₁ : (⟨a, b₁, true⟩ : TriTile) ∉ hexPolyiamond R)
    (h₂ : (⟨a, b₂, true⟩ : TriTile) ∉ hexPolyiamond R) :
    (polyiamondComplGraph (hexPolyiamond R)).Reachable
      ⟨⟨a, b₁, true⟩, h₁⟩ ⟨⟨a, b₂, true⟩, h₂⟩ := by
  let G := polyiamondComplGraph (hexPolyiamond R)
  have hnot : ∀ (b : ℤ) (u : Bool), (⟨a, b, u⟩ : TriTile) ∉ hexPolyiamond R := by
    intro b u h; rw [mem_hexPolyiamond] at h; dsimp at h; omega
  have h0 : ∀ b : ℤ,
      G.Reachable ⟨⟨a, 0, true⟩, hnot 0 true⟩ ⟨⟨a, b, true⟩, hnot b true⟩ := by
    intro b
    refine Int.induction_on b (SimpleGraph.Reachable.refl _) ?_ ?_
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} := ⟨⟨a, k + 1, false⟩, hnot (k + 1) false⟩
      exact ih.trans ((show G.Adj _ mid by simp [G, mid]).reachable.trans
        (show G.Adj mid _ by simp [G, mid]).reachable)
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} :=
        ⟨⟨a, -(k : ℤ), false⟩, hnot (-(k : ℤ)) false⟩
      exact ih.trans ((show G.Adj _ mid by simp [G, mid]).reachable.trans
        (show G.Adj mid _ by simp [G, mid]).reachable)
  exact (h0 b₁).symm.trans (h0 b₂)

private lemma hexCompl_reach_const_s2 (R : ℕ) {b : ℤ} (hb : (R : ℤ) ≤ b ∨ b < -(R : ℤ))
    (a₁ a₂ : ℤ) (h₁ : (⟨a₁, b, true⟩ : TriTile) ∉ hexPolyiamond R)
    (h₂ : (⟨a₂, b, true⟩ : TriTile) ∉ hexPolyiamond R) :
    (polyiamondComplGraph (hexPolyiamond R)).Reachable
      ⟨⟨a₁, b, true⟩, h₁⟩ ⟨⟨a₂, b, true⟩, h₂⟩ := by
  let G := polyiamondComplGraph (hexPolyiamond R)
  have hnot : ∀ (a : ℤ) (u : Bool), (⟨a, b, u⟩ : TriTile) ∉ hexPolyiamond R := by
    intro a u h; rw [mem_hexPolyiamond] at h; dsimp at h; omega
  have h0 : ∀ a : ℤ,
      G.Reachable ⟨⟨0, b, true⟩, hnot 0 true⟩ ⟨⟨a, b, true⟩, hnot a true⟩ := by
    intro a
    refine Int.induction_on a (SimpleGraph.Reachable.refl _) ?_ ?_
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} := ⟨⟨k, b, false⟩, hnot k false⟩
      exact ih.trans ((show G.Adj _ mid by simp [G, mid]).reachable.trans
        (show G.Adj mid _ by simp [G, mid]).reachable)
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} :=
        ⟨⟨-(k : ℤ) - 1, b, false⟩, hnot (-(k : ℤ) - 1) false⟩
      exact ih.trans ((show G.Adj _ mid by simp [G, mid]).reachable.trans
        (show G.Adj mid _ by simp [G, mid]).reachable)
  exact (h0 a₁).symm.trans (h0 a₂)

private lemma hexCompl_reach_const_s3 (R : ℕ) {d : ℤ} (hd : (R : ℤ) ≤ d ∨ d < -(R : ℤ))
    (a₁ a₂ : ℤ) (h₁ : (⟨a₁, a₁ + d, true⟩ : TriTile) ∉ hexPolyiamond R)
    (h₂ : (⟨a₂, a₂ + d, true⟩ : TriTile) ∉ hexPolyiamond R) :
    (polyiamondComplGraph (hexPolyiamond R)).Reachable
      ⟨⟨a₁, a₁ + d, true⟩, h₁⟩ ⟨⟨a₂, a₂ + d, true⟩, h₂⟩ := by
  let G := polyiamondComplGraph (hexPolyiamond R)
  have hnotUp : ∀ a : ℤ, (⟨a, a + d, true⟩ : TriTile) ∉ hexPolyiamond R := by
    intro a h; rw [mem_hexPolyiamond, TriTile.s3_up] at h; dsimp at h; omega
  have hnotDown : ∀ a : ℤ, (⟨a, a + d + 1, false⟩ : TriTile) ∉ hexPolyiamond R := by
    intro a h; rw [mem_hexPolyiamond, TriTile.s3_down] at h; dsimp at h; omega
  have h0 : ∀ a : ℤ,
      G.Reachable ⟨⟨0, 0 + d, true⟩, hnotUp 0⟩ ⟨⟨a, a + d, true⟩, hnotUp a⟩ := by
    intro a
    refine Int.induction_on a (SimpleGraph.Reachable.refl _) ?_ ?_
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} := ⟨⟨k, k + d + 1, false⟩, hnotDown k⟩
      have a1 : G.Adj ⟨⟨k, k + d, true⟩, hnotUp k⟩ mid := by simp [G, mid]
      have a2 : G.Adj mid ⟨⟨k + 1, k + 1 + d, true⟩, hnotUp (k + 1)⟩ := by
        simp only [G, mid, polyiamondComplGraph_adj, triTileGraph_adj, triTileNeighbors_down,
          Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true, true_and]
        left; omega
      exact ih.trans (a1.reachable.trans a2.reachable)
    · intro k ih
      let mid : {t : TriTile // t ∉ hexPolyiamond R} :=
        ⟨⟨-(k : ℤ) - 1, -(k : ℤ) - 1 + d + 1, false⟩, hnotDown (-(k : ℤ) - 1)⟩
      have a1 : G.Adj ⟨⟨-(k : ℤ), -(k : ℤ) + d, true⟩, hnotUp (-(k : ℤ))⟩ mid := by
        simp only [G, mid, polyiamondComplGraph_adj, triTileGraph_adj, triTileNeighbors_up,
          Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true, true_and]
        left; omega
      have a2 : G.Adj mid ⟨⟨-(k : ℤ) - 1, -(k : ℤ) - 1 + d, true⟩, hnotUp (-(k : ℤ) - 1)⟩ := by
        simp only [G, mid, polyiamondComplGraph_adj, triTileGraph_adj, triTileNeighbors_down,
          Finset.mem_insert, Finset.mem_singleton, TriTile.mk.injEq, and_true, true_and]
        right; left; omega
      exact ih.trans (a1.reachable.trans a2.reachable)
  exact (h0 a₁).symm.trans (h0 a₂)

/-- The complement graph `polyiamondComplGraph (hexPolyiamond R)` of any regular hexagon
$\mathrm{Hex}_R$ is connected. -/
theorem hexCompl_connected (R : ℕ) : (polyiamondComplGraph (hexPolyiamond R)).Connected := by
  let H := hexPolyiamond R
  let G := polyiamondComplGraph H
  let base : {t : TriTile // t ∉ H} := ⟨⟨R, R, true⟩, notMem_hexPolyiamond_base R⟩
  have hup : ∀ (a b : ℤ) (hab : (⟨a, b, true⟩ : TriTile) ∉ H),
      G.Reachable ⟨⟨a, b, true⟩, hab⟩ base := by
    intro a b hab
    have hr_s1 : (R : ℤ) ≤ (R : ℤ) ∨ (R : ℤ) < -(R : ℤ) := Or.inl le_rfl
    have hcases : ((R : ℤ) ≤ a ∨ a < -(R : ℤ)) ∨ ((R : ℤ) ≤ b ∨ b < -(R : ℤ)) ∨
        ((R : ℤ) ≤ b - a ∨ b - a < -(R : ℤ)) := by
      have h' := hab; rw [mem_hexPolyiamond, TriTile.s3_up] at h'; dsimp at h'; omega
    rcases hcases with ha | hb | hd
    · have hm : (⟨a, R, true⟩ : TriTile) ∉ H := by simp [H, mem_hexPolyiamond]
      exact (hexCompl_reach_const_s1 R ha b R hab hm).trans
        (hexCompl_reach_const_s2 R hr_s1 a R hm base.2)
    · have hm : (⟨R, b, true⟩ : TriTile) ∉ H := by simp [H, mem_hexPolyiamond]
      exact (hexCompl_reach_const_s2 R hb a R hab hm).trans
        (hexCompl_reach_const_s1 R hr_s1 b R hm base.2)
    · have hm : (⟨(R : ℤ), (R : ℤ) + (b - a), true⟩ : TriTile) ∉ H := by
        simp [H, mem_hexPolyiamond]
      have h1 : (⟨a, a + (b - a), true⟩ : TriTile) ∉ H := by
        rwa [show a + (b - a) = b by ring]
      have hstep := hexCompl_reach_const_s3 R hd a R h1 hm
      have heq : (⟨⟨a, b, true⟩, hab⟩ : {t : TriTile // t ∉ H}) =
          ⟨⟨a, a + (b - a), true⟩, h1⟩ := Subtype.ext (TriTile.ext rfl (by ring) rfl)
      rw [heq]
      exact hstep.trans (hexCompl_reach_const_s1 R hr_s1 ((R : ℤ) + (b - a)) R hm base.2)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨base, fun ⟨⟨a, b, u⟩, ht⟩ ↦ ?_⟩
  symm
  cases u
  · by_cases hs3 : b - a - 1 < -(R : ℤ)
    · have hup' : (⟨a + 1, b, true⟩ : TriTile) ∉ H := by
        simp only [H, mem_hexPolyiamond, TriTile.s3_up]; omega
      exact (show G.Adj _ ⟨⟨a + 1, b, true⟩, hup'⟩ by simp [G]).reachable.trans (hup (a + 1) b hup')
    · have hup' : (⟨a, b, true⟩ : TriTile) ∉ H := by
        have ht' := ht; simp only [H, mem_hexPolyiamond, TriTile.s3_down, TriTile.s3_up] at ht' ⊢
        omega
      exact (show G.Adj _ ⟨⟨a, b, true⟩, hup'⟩ by simp [G]).reachable.trans (hup a b hup')
  · exact hup a b ht

/-- The complement `(hexPolyiamond R : Set TriTile)ᶜ` of any regular hexagon $\mathrm{Hex}_R$
is infinite. -/
theorem hexCompl_infinite (R : ℕ) : ((hexPolyiamond R : Set TriTile)ᶜ).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (⟨(R : ℤ) + n, R, true⟩ : TriTile)) ?_ ?_
  · intro m n h; have hs1 := congrArg TriTile.s1 h; dsimp at hs1; omega
  · intro n h; rw [Finset.mem_coe, mem_hexPolyiamond] at h; dsimp at h; omega

end ComplementConnectivity

section OuterRegionAndHoles

/-- The outer region of a finite tile configuration `P`: all tiles `t ∉ P` whose connected
component in `polyiamondComplGraph P` is infinite. -/
def polyiamondOuterRegion (P : Finset TriTile) : Set TriTile :=
  {t : TriTile | ∃ ht : t ∉ P,
    Set.Infinite (((polyiamondComplGraph P).connectedComponentMk ⟨t, ht⟩).supp)}

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondOuterRegion`. -/
lemma polyiamondOuterRegion_def (P : Finset TriTile) :
    polyiamondOuterRegion P =
      {t : TriTile | ∃ ht : t ∉ P,
        Set.Infinite (((polyiamondComplGraph P).connectedComponentMk ⟨t, ht⟩).supp)} := rfl

/-- Every tile in `polyiamondOuterRegion P` lies outside `P`. -/
lemma notMem_of_mem_polyiamondOuterRegion {P : Finset TriTile} {t : TriTile}
    (ht : t ∈ polyiamondOuterRegion P) : t ∉ P :=
  ht.1

/-- Tiles reachable from each other in `polyiamondComplGraph P` lie simultaneously in or outside
`polyiamondOuterRegion P`. -/
lemma mem_polyiamondOuterRegion_of_reachable {P : Finset TriTile} {t₁ t₂ : TriTile}
    {h₁ : t₁ ∉ P} {h₂ : t₂ ∉ P}
    (hr : (polyiamondComplGraph P).Reachable ⟨t₁, h₁⟩ ⟨t₂, h₂⟩)
    (ht₁ : t₁ ∈ polyiamondOuterRegion P) : t₂ ∈ polyiamondOuterRegion P := by
  rcases ht₁ with ⟨h₁', hinf⟩
  refine ⟨h₂, ?_⟩
  have hcomp : (polyiamondComplGraph P).connectedComponentMk ⟨t₁, h₁'⟩ =
      (polyiamondComplGraph P).connectedComponentMk ⟨t₂, h₂⟩ :=
    SimpleGraph.ConnectedComponent.sound hr
  rwa [← hcomp]

/-- If `P ⊆ hexPolyiamond R`, every tile outside `hexPolyiamond R` lies in
`polyiamondOuterRegion P`. -/
theorem notMem_hexPolyiamond_mem_outerRegion {P : Finset TriTile} {R : ℕ}
    (hPR : P ⊆ hexPolyiamond R) {t : TriTile} (ht : t ∉ hexPolyiamond R) :
    t ∈ polyiamondOuterRegion P := by
  have htP : t ∉ P := fun h ↦ ht (hPR h)
  refine ⟨htP, ?_⟩
  let f : ℕ → {x : TriTile // x ∉ P} := fun n ↦
    ⟨⟨(R : ℤ) + n, R, true⟩, fun h ↦ by
      have hm := mem_hexPolyiamond.mp (hPR h); dsimp at hm; omega⟩
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
  · intro m n h; have hs1 := congrArg (fun z : {x : TriTile // x ∉ P} ↦ z.1.s1) h
    dsimp [f] at hs1; omega
  · intro n
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    have hfn : (⟨(R : ℤ) + n, R, true⟩ : TriTile) ∉ hexPolyiamond R := by
      simp [mem_hexPolyiamond]
    exact ((hexCompl_connected R) ⟨⟨(R : ℤ) + n, R, true⟩, hfn⟩ ⟨t, ht⟩).map
      (complHomOfSubset hPR)

/-- Characterization of `polyiamondOuterRegion P` via reachability to `⟨R, R, true⟩` whenever
`P ⊆ hexPolyiamond R`. -/
theorem mem_polyiamondOuterRegion_iff_reachable {P : Finset TriTile} {R : ℕ}
    (hPR : P ⊆ hexPolyiamond R) {t : TriTile} :
    t ∈ polyiamondOuterRegion P ↔
      ∃ ht : t ∉ P, (polyiamondComplGraph P).Reachable ⟨t, ht⟩
        ⟨⟨R, R, true⟩, fun h ↦ notMem_hexPolyiamond_base R (hPR h)⟩ := by
  let base : {x : TriTile // x ∉ P} :=
    ⟨⟨R, R, true⟩, fun h ↦ notMem_hexPolyiamond_base R (hPR h)⟩
  constructor
  · rintro ⟨ht, hinf⟩
    refine ⟨ht, ?_⟩
    have hfin : {u : {x : TriTile // x ∉ P} | u.1 ∈ hexPolyiamond R}.Finite :=
      (hexPolyiamond R).finite_toSet.preimage Subtype.val_injective.injOn
    obtain ⟨u, huC, huH⟩ := (hinf.sdiff hfin).nonempty
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at huC
    have hreach2 : (polyiamondComplGraph P).Reachable u base :=
      ((hexCompl_connected R) ⟨u.1, huH⟩ ⟨⟨R, R, true⟩, notMem_hexPolyiamond_base R⟩).map
        (complHomOfSubset hPR)
    exact huC.symm.trans hreach2
  · rintro ⟨ht, hr⟩
    exact mem_polyiamondOuterRegion_of_reachable hr.symm
      (notMem_hexPolyiamond_mem_outerRegion hPR (notMem_hexPolyiamond_base R))

/-- Any two tiles in `polyiamondOuterRegion P` are mutually reachable in
`polyiamondComplGraph P`. -/
theorem reachable_of_mem_polyiamondOuterRegion {P : Finset TriTile} {t₁ t₂ : TriTile}
    (ht₁ : t₁ ∈ polyiamondOuterRegion P) (ht₂ : t₂ ∈ polyiamondOuterRegion P) :
    ∃ (h₁ : t₁ ∉ P) (h₂ : t₂ ∉ P), (polyiamondComplGraph P).Reachable ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ := by
  obtain ⟨R, hPR⟩ := exists_subset_hexPolyiamond P
  obtain ⟨h₁, r₁⟩ := (mem_polyiamondOuterRegion_iff_reachable hPR).mp ht₁
  obtain ⟨h₂, r₂⟩ := (mem_polyiamondOuterRegion_iff_reachable hPR).mp ht₂
  exact ⟨h₁, h₂, r₁.trans r₂.symm⟩

/-- Every tile outside `polyiamondOuterRegion P` belongs to `hexPolyiamond R` whenever
`P ⊆ hexPolyiamond R`. -/
lemma mem_hexPolyiamond_of_notMem_outerRegion {P : Finset TriTile} {R : ℕ}
    (hPR : P ⊆ hexPolyiamond R) {t : TriTile} (ht : t ∉ polyiamondOuterRegion P) :
    t ∈ hexPolyiamond R := by
  by_contra h
  exact ht (notMem_hexPolyiamond_mem_outerRegion hPR h)

/-- The finite set of hole tiles of `P`: all tiles `t ∉ P` that do not belong to
`polyiamondOuterRegion P`. -/
noncomputable def polyiamondHoleTiles (P : Finset TriTile) : Finset TriTile :=
  @Finset.filter TriTile (fun t ↦ t ∉ P ∧ t ∉ polyiamondOuterRegion P) (Classical.decPred _)
    (hexPolyiamond (exists_subset_hexPolyiamond P).choose)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondHoleTiles`. -/
lemma polyiamondHoleTiles_def (P : Finset TriTile) :
    polyiamondHoleTiles P =
      @Finset.filter TriTile (fun t ↦ t ∉ P ∧ t ∉ polyiamondOuterRegion P)
        (Classical.decPred _) (hexPolyiamond (exists_subset_hexPolyiamond P).choose) := rfl

/-- Membership characterization for `polyiamondHoleTiles P`. -/
@[simp] lemma mem_polyiamondHoleTiles {P : Finset TriTile} {t : TriTile} :
    t ∈ polyiamondHoleTiles P ↔ t ∉ P ∧ t ∉ polyiamondOuterRegion P := by
  rw [polyiamondHoleTiles_def, @Finset.mem_filter]
  refine ⟨fun h ↦ h.2, fun ⟨htP, htOut⟩ ↦ ⟨?_, htP, htOut⟩⟩
  exact mem_hexPolyiamond_of_notMem_outerRegion (exists_subset_hexPolyiamond P).choose_spec htOut

/-- The connected hole component of `P` containing `t`. -/
noncomputable def polyiamondHoleComponent (P : Finset TriTile) (t : TriTile) : Finset TriTile :=
  @Finset.filter TriTile
    (fun s ↦ ∃ (ht : t ∉ P) (hs : s ∉ P), (polyiamondComplGraph P).Reachable ⟨t, ht⟩ ⟨s, hs⟩)
    (Classical.decPred _) (polyiamondHoleTiles P)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondHoleComponent`. -/
lemma polyiamondHoleComponent_def (P : Finset TriTile) (t : TriTile) :
    polyiamondHoleComponent P t =
      @Finset.filter TriTile
        (fun s ↦ ∃ (ht : t ∉ P) (hs : s ∉ P),
          (polyiamondComplGraph P).Reachable ⟨t, ht⟩ ⟨s, hs⟩)
        (Classical.decPred _) (polyiamondHoleTiles P) := rfl

/-- Membership characterization for `polyiamondHoleComponent P t`. -/
lemma mem_polyiamondHoleComponent {P : Finset TriTile} {t s : TriTile} :
    s ∈ polyiamondHoleComponent P t ↔
      s ∈ polyiamondHoleTiles P ∧
        ∃ (ht : t ∉ P) (hs : s ∉ P), (polyiamondComplGraph P).Reachable ⟨t, ht⟩ ⟨s, hs⟩ := by
  rw [polyiamondHoleComponent_def, @Finset.mem_filter]

/-- A hole tile belongs to its own hole component. -/
lemma mem_polyiamondHoleComponent_self {P : Finset TriTile} {t : TriTile}
    (ht : t ∈ polyiamondHoleTiles P) : t ∈ polyiamondHoleComponent P t := by
  have htP : t ∉ P := (mem_polyiamondHoleTiles.mp ht).1
  exact mem_polyiamondHoleComponent.mpr ⟨ht, htP, htP, SimpleGraph.Reachable.refl _⟩

/-- Two hole components sharing an element are equal. -/
lemma polyiamondHoleComponent_eq_of_mem {P : Finset TriTile} {t s : TriTile}
    (h : s ∈ polyiamondHoleComponent P t) :
    polyiamondHoleComponent P t = polyiamondHoleComponent P s := by
  obtain ⟨_, htP, hsP, hts⟩ := mem_polyiamondHoleComponent.mp h
  ext x
  simp only [mem_polyiamondHoleComponent]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨_, hxP, htx⟩; exact ⟨hsP, hxP, hts.symm.trans htx⟩
  · rintro ⟨_, hxP, hsx⟩; exact ⟨htP, hxP, hts.trans hsx⟩

/-- The finite collection of connected holes of `P`. -/
noncomputable def polyiamondHoles (P : Finset TriTile) : Finset (Finset TriTile) :=
  (polyiamondHoleTiles P).image (polyiamondHoleComponent P)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondHoles`. -/
lemma polyiamondHoles_def (P : Finset TriTile) :
    polyiamondHoles P = (polyiamondHoleTiles P).image (polyiamondHoleComponent P) := rfl

/-- The number of connected holes of `P`. -/
noncomputable def polyiamondNumHoles (P : Finset TriTile) : ℕ :=
  (polyiamondHoles P).card

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondNumHoles`. -/
lemma polyiamondNumHoles_def (P : Finset TriTile) :
    polyiamondNumHoles P = (polyiamondHoles P).card := rfl

private lemma walk_induce_hole {P : Finset TriTile} {t : TriTile}
    (ht : t ∈ polyiamondHoleTiles P) {a b : {x : TriTile // x ∉ P}}
    (ha : (polyiamondComplGraph P).Reachable ⟨t, (mem_polyiamondHoleTiles.mp ht).1⟩ a)
    (p : (polyiamondComplGraph P).Walk a b) :
    ∀ haH : a.1 ∈ polyiamondHoleComponent P t, ∀ hbH : b.1 ∈ polyiamondHoleComponent P t,
      (polyiamondGraph (polyiamondHoleComponent P t)).Reachable ⟨a.1, haH⟩ ⟨b.1, hbH⟩ := by
  induction p with
  | nil => intro haH hbH; exact SimpleGraph.Reachable.refl _
  | @cons a c b hadj p' ih =>
    intro haH hbH
    have hc : (polyiamondComplGraph P).Reachable
        ⟨t, (mem_polyiamondHoleTiles.mp ht).1⟩ c := ha.trans hadj.reachable
    have hcOut : c.1 ∉ polyiamondOuterRegion P := fun h ↦
      (mem_polyiamondHoleTiles.mp ht).2 (mem_polyiamondOuterRegion_of_reachable hc.symm h)
    have hcH : c.1 ∈ polyiamondHoleComponent P t :=
      mem_polyiamondHoleComponent.mpr
        ⟨mem_polyiamondHoleTiles.mpr ⟨c.2, hcOut⟩, (mem_polyiamondHoleTiles.mp ht).1, c.2, hc⟩
    have hadj' : (polyiamondGraph (polyiamondHoleComponent P t)).Adj ⟨a.1, haH⟩ ⟨c.1, hcH⟩ := hadj
    exact hadj'.reachable.trans (ih hc hcH hbH)

/-- Every hole `H ∈ polyiamondHoles P` is a connected polyiamond. -/
theorem isPolyiamond_of_mem_polyiamondHoles {P H : Finset TriTile}
    (hH : H ∈ polyiamondHoles P) : IsPolyiamond H := by
  rw [polyiamondHoles_def, Finset.mem_image] at hH
  obtain ⟨t, ht, rfl⟩ := hH
  have htH : t ∈ polyiamondHoleComponent P t := mem_polyiamondHoleComponent_self ht
  have : Nonempty ↥(polyiamondHoleComponent P t) := ⟨⟨t, htH⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  obtain ⟨_, htP, huP, htu⟩ := mem_polyiamondHoleComponent.mp u.2
  obtain ⟨_, _, hvP, htv⟩ := mem_polyiamondHoleComponent.mp v.2
  obtain ⟨p⟩ := htu.symm.trans htv
  exact walk_induce_hole ht htu p u.2 v.2

/-- Every hole `H ∈ polyiamondHoles P` is a subset of `polyiamondHoleTiles P`. -/
lemma subset_polyiamondHoleTiles_of_mem_polyiamondHoles {P H : Finset TriTile}
    (hH : H ∈ polyiamondHoles P) : H ⊆ polyiamondHoleTiles P := by
  rw [polyiamondHoles_def, Finset.mem_image] at hH
  obtain ⟨t, _, rfl⟩ := hH
  exact fun s hs ↦ (mem_polyiamondHoleComponent.mp hs).1

/-- Every hole `H ∈ polyiamondHoles P` is disjoint from `P`. -/
lemma disjoint_of_mem_polyiamondHoles {P H : Finset TriTile}
    (hH : H ∈ polyiamondHoles P) : Disjoint H P := by
  refine Finset.disjoint_left.mpr fun s hs ↦ ?_
  exact (mem_polyiamondHoleTiles.mp (subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hs)).1

/-- Any lattice neighbor outside a hole `H ∈ polyiamondHoles P` of a tile in `H` must belong
to `P`. -/
theorem neighbor_mem_of_mem_hole {P H : Finset TriTile} (hH : H ∈ polyiamondHoles P)
    {u : TriTile} (hu : u ∈ H) {w : TriTile} (hw : w ∈ triTileNeighbors u) (hwH : w ∉ H) :
    w ∈ P := by
  rw [polyiamondHoles_def, Finset.mem_image] at hH
  obtain ⟨t, ht, rfl⟩ := hH
  by_contra hwP
  obtain ⟨_, htP, huP, htu⟩ := mem_polyiamondHoleComponent.mp hu
  have hadj : (polyiamondComplGraph P).Adj ⟨u, huP⟩ ⟨w, hwP⟩ := triTileGraph_adj.mpr hw
  have htw : (polyiamondComplGraph P).Reachable ⟨t, htP⟩ ⟨w, hwP⟩ := htu.trans hadj.reachable
  have hwOut : w ∉ polyiamondOuterRegion P := fun h ↦
    (mem_polyiamondHoleTiles.mp ht).2 (mem_polyiamondOuterRegion_of_reachable htw.symm h)
  exact hwH (mem_polyiamondHoleComponent.mpr ⟨mem_polyiamondHoleTiles.mpr ⟨hwP, hwOut⟩,
    htP, hwP, htw⟩)

/-- Distinct holes in `polyiamondHoles P` are pairwise disjoint. -/
theorem pairwiseDisjoint_polyiamondHoles (P : Finset TriTile) :
    (polyiamondHoles P : Set (Finset TriTile)).PairwiseDisjoint id := by
  intro H₁ hH₁ H₂ hH₂ hne
  change Disjoint H₁ H₂
  refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
  rw [Finset.mem_coe, polyiamondHoles_def, Finset.mem_image] at hH₁ hH₂
  obtain ⟨t₁, _, rfl⟩ := hH₁
  obtain ⟨t₂, _, rfl⟩ := hH₂
  exact hne ((polyiamondHoleComponent_eq_of_mem hs₁).trans
    (polyiamondHoleComponent_eq_of_mem hs₂).symm)

/-- The holes of `P` partition `polyiamondHoleTiles P`. -/
theorem biUnion_polyiamondHoles (P : Finset TriTile) :
    (polyiamondHoles P).biUnion id = polyiamondHoleTiles P := by
  ext s
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨H, hH, hsH⟩; exact subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hsH
  · intro hs
    refine ⟨polyiamondHoleComponent P s, ?_, mem_polyiamondHoleComponent_self hs⟩
    rw [polyiamondHoles_def]
    exact Finset.mem_image_of_mem (polyiamondHoleComponent P) hs

/-- The number of hole tiles of `P` equals the sum of the areas of its connected holes. -/
theorem card_polyiamondHoleTiles_eq_sum (P : Finset TriTile) :
    (polyiamondHoleTiles P).card = ∑ H ∈ polyiamondHoles P, H.card := by
  rw [← biUnion_polyiamondHoles P, Finset.card_biUnion (pairwiseDisjoint_polyiamondHoles P)]
  simp

/-- The number of holes of `P` is at most the number of hole tiles. -/
lemma polyiamondNumHoles_le_card_holeTiles (P : Finset TriTile) :
    polyiamondNumHoles P ≤ (polyiamondHoleTiles P).card := by
  rw [polyiamondNumHoles_def, polyiamondHoles_def]
  exact Finset.card_image_le

/-- The number of holes of `P` is at most the sum of the areas of its holes. -/
lemma polyiamondNumHoles_le_sum_card (P : Finset TriTile) :
    polyiamondNumHoles P ≤ ∑ H ∈ polyiamondHoles P, H.card := by
  rw [← card_polyiamondHoleTiles_eq_sum]
  exact polyiamondNumHoles_le_card_holeTiles P

end OuterRegionAndHoles

section FilledAndPerimeter

/-- The filled configuration `P ∪ polyiamondHoleTiles P` obtained by filling all holes of `P`. -/
noncomputable def filledPolyiamond (P : Finset TriTile) : Finset TriTile :=
  P ∪ polyiamondHoleTiles P

/-- Definitional unfolding of `Combinatorics.Grid.filledPolyiamond`. -/
lemma filledPolyiamond_def (P : Finset TriTile) :
    filledPolyiamond P = P ∪ polyiamondHoleTiles P := rfl

/-- Membership characterization for `filledPolyiamond P`. -/
@[simp] lemma mem_filledPolyiamond {P : Finset TriTile} {t : TriTile} :
    t ∈ filledPolyiamond P ↔ t ∉ polyiamondOuterRegion P := by
  rw [filledPolyiamond_def, Finset.mem_union, mem_polyiamondHoleTiles]
  by_cases ht : t ∈ P
  · exact ⟨fun _ h ↦ notMem_of_mem_polyiamondOuterRegion h ht, fun _ ↦ Or.inl ht⟩
  · simp [ht]

/-- The area of `filledPolyiamond P` equals `|P|` plus the total area of the holes of `P`. -/
theorem card_filledPolyiamond (P : Finset TriTile) :
    (filledPolyiamond P).card = P.card + ∑ H ∈ polyiamondHoles P, H.card := by
  have hdisj : Disjoint P (polyiamondHoleTiles P) :=
    Finset.disjoint_left.mpr fun t htP htH ↦ (mem_polyiamondHoleTiles.mp htH).1 htP
  rw [filledPolyiamond_def, Finset.card_union_of_disjoint hdisj, card_polyiamondHoleTiles_eq_sum]

private lemma walk_exit_hole_to_polyiamond {P H : Finset TriTile} (hH : H ∈ polyiamondHoles P)
    {x y : TriTile} (q : triTileGraph.Walk x y) :
    y ∉ H → ∀ hx : x ∈ H, ∃ (w : TriTile) (hw : w ∈ P),
      (polyiamondGraph (filledPolyiamond P)).Reachable
        ⟨x, Finset.mem_union_right P (subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hx)⟩
        ⟨w, Finset.mem_union_left (polyiamondHoleTiles P) hw⟩ := by
  induction q with
  | nil => exact fun hy hx ↦ absurd hx hy
  | @cons x z y hadj q' ih =>
    intro hy hx
    have hxF : x ∈ filledPolyiamond P :=
      Finset.mem_union_right P (subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hx)
    by_cases hz : z ∈ H
    · obtain ⟨w, hwP, hzw⟩ := ih hy hz
      have hzF : z ∈ filledPolyiamond P :=
        Finset.mem_union_right P (subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hz)
      exact ⟨w, hwP, (show (polyiamondGraph (filledPolyiamond P)).Adj ⟨x, hxF⟩ ⟨z, hzF⟩ from
        hadj).reachable.trans hzw⟩
    · have hzP : z ∈ P := neighbor_mem_of_mem_hole hH hx (triTileGraph_adj.mp hadj) hz
      have hzF : z ∈ filledPolyiamond P := Finset.mem_union_left (polyiamondHoleTiles P) hzP
      exact ⟨z, hzP, (show (polyiamondGraph (filledPolyiamond P)).Adj ⟨x, hxF⟩ ⟨z, hzF⟩ from
        hadj).reachable⟩

/-- Filling the holes of a connected polyiamond preserves connectedness. -/
theorem isPolyiamond_filledPolyiamond {P : Finset TriTile} (hP : IsPolyiamond P) :
    IsPolyiamond (filledPolyiamond P) := by
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  have hp₀F : p₀ ∈ filledPolyiamond P := Finset.mem_union_left _ hp₀
  have : Nonempty ↥(filledPolyiamond P) := ⟨⟨p₀, hp₀F⟩⟩
  rw [isPolyiamond_iff, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨p₀, hp₀F⟩, fun x ↦ ?_⟩
  symm
  let incl : polyiamondGraph P →g polyiamondGraph (filledPolyiamond P) :=
    ⟨fun u ↦ ⟨u.1, Finset.mem_union_left _ u.2⟩, fun h ↦ h⟩
  have hreachP : ∀ w : TriTile, ∀ hw : w ∈ P,
      (polyiamondGraph (filledPolyiamond P)).Reachable
        ⟨w, Finset.mem_union_left _ hw⟩ ⟨p₀, hp₀F⟩ := fun w hw ↦
    (hP.preconnected ⟨w, hw⟩ ⟨p₀, hp₀⟩).map incl
  by_cases hxP : x.1 ∈ P
  · exact hreachP x.1 hxP
  · have hxHT : x.1 ∈ polyiamondHoleTiles P :=
      mem_polyiamondHoleTiles.mpr ⟨hxP, mem_filledPolyiamond.mp x.2⟩
    have hxH : x.1 ∈ polyiamondHoleComponent P x.1 := mem_polyiamondHoleComponent_self hxHT
    have hH : polyiamondHoleComponent P x.1 ∈ polyiamondHoles P := by
      rw [polyiamondHoles_def]; exact Finset.mem_image_of_mem _ hxHT
    obtain ⟨R, hPR⟩ := exists_subset_hexPolyiamond P
    let y : TriTile := ⟨R, R, true⟩
    have hyOut : y ∈ polyiamondOuterRegion P :=
      notMem_hexPolyiamond_mem_outerRegion hPR (notMem_hexPolyiamond_base R)
    have hyH : y ∉ polyiamondHoleComponent P x.1 := fun hy ↦
      (mem_polyiamondHoleTiles.mp
        (subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hy)).2 hyOut
    obtain ⟨q⟩ := connected_triTileGraph x.1 y
    obtain ⟨w, hwP, hxw⟩ := walk_exit_hole_to_polyiamond hH q hyH hxH
    exact hxw.trans (hreachP w hwP)

/-- The outer exposed boundary edges `(u, w)` of `P` with `w ∈ polyiamondOuterRegion P`. -/
noncomputable def polyiamondOuterBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  @Finset.filter (TriTile × TriTile) (fun e ↦ e.2 ∈ polyiamondOuterRegion P)
    (Classical.decPred _) (polyiamondExposedBoundary P)

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondOuterBoundary`. -/
lemma polyiamondOuterBoundary_def (P : Finset TriTile) :
    polyiamondOuterBoundary P =
      @Finset.filter (TriTile × TriTile) (fun e ↦ e.2 ∈ polyiamondOuterRegion P)
        (Classical.decPred _) (polyiamondExposedBoundary P) := rfl

/-- Membership characterization for `polyiamondOuterBoundary P`. -/
lemma mem_polyiamondOuterBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ polyiamondOuterBoundary P ↔
      e.1 ∈ P ∧ e.2 ∈ polyiamondOuterRegion P ∧ triTileGraph.Adj e.1 e.2 := by
  rw [polyiamondOuterBoundary_def, @Finset.mem_filter, mem_polyiamondExposedBoundary]
  exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, notMem_of_mem_polyiamondOuterRegion h2, h3⟩, h2⟩⟩

/-- The hole exposed boundary edges `(u, w)` of `P` with `w ∈ polyiamondHoleTiles P`. -/
noncomputable def polyiamondHoleBoundary (P : Finset TriTile) : Finset (TriTile × TriTile) :=
  (polyiamondExposedBoundary P).filter fun e ↦ e.2 ∈ polyiamondHoleTiles P

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondHoleBoundary`. -/
lemma polyiamondHoleBoundary_def (P : Finset TriTile) :
    polyiamondHoleBoundary P =
      (polyiamondExposedBoundary P).filter fun e ↦ e.2 ∈ polyiamondHoleTiles P := rfl

/-- Membership characterization for `polyiamondHoleBoundary P`. -/
lemma mem_polyiamondHoleBoundary {P : Finset TriTile} {e : TriTile × TriTile} :
    e ∈ polyiamondHoleBoundary P ↔
      e.1 ∈ P ∧ e.2 ∈ polyiamondHoleTiles P ∧ triTileGraph.Adj e.1 e.2 := by
  rw [polyiamondHoleBoundary_def, Finset.mem_filter, mem_polyiamondExposedBoundary]
  exact ⟨fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, (mem_polyiamondHoleTiles.mp h2).1, h3⟩, h2⟩⟩

/-- The outer perimeter $p_{\mathrm{out}}(P)$ of `P`. -/
noncomputable def polyiamondOuterPerimeter (P : Finset TriTile) : ℕ :=
  (polyiamondOuterBoundary P).card

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondOuterPerimeter`. -/
lemma polyiamondOuterPerimeter_def (P : Finset TriTile) :
    polyiamondOuterPerimeter P = (polyiamondOuterBoundary P).card := rfl

/-- The hole perimeter $p_{\mathrm{hole}}(P)$ of `P`. -/
noncomputable def polyiamondHolePerimeter (P : Finset TriTile) : ℕ :=
  (polyiamondHoleBoundary P).card

/-- Definitional unfolding of `Combinatorics.Grid.polyiamondHolePerimeter`. -/
lemma polyiamondHolePerimeter_def (P : Finset TriTile) :
    polyiamondHolePerimeter P = (polyiamondHoleBoundary P).card := rfl

/-- **Perimeter decomposition**: $p(P) = p_{\mathrm{out}}(P) + p_{\mathrm{hole}}(P)$. -/
theorem polyiamondPerimeter_eq_outer_add_hole (P : Finset TriTile) :
    polyiamondPerimeter P = polyiamondOuterPerimeter P + polyiamondHolePerimeter P := by
  classical
  have hhole : polyiamondHoleBoundary P =
      (polyiamondExposedBoundary P).filter (fun e ↦ ¬ e.2 ∈ polyiamondOuterRegion P) := by
    ext e
    simp only [mem_polyiamondHoleBoundary, Finset.mem_filter, mem_polyiamondExposedBoundary,
      mem_polyiamondHoleTiles]
    tauto
  have hout : polyiamondOuterBoundary P =
      (polyiamondExposedBoundary P).filter (fun e ↦ e.2 ∈ polyiamondOuterRegion P) := by
    ext e
    simp only [mem_polyiamondOuterBoundary, Finset.mem_filter, mem_polyiamondExposedBoundary]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, notMem_of_mem_polyiamondOuterRegion h2, h3⟩, h2⟩,
      fun ⟨⟨h1, _, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [polyiamondPerimeter_def, polyiamondOuterPerimeter_def, polyiamondHolePerimeter_def,
    hout, hhole, Finset.card_filter_add_card_filter_not]

/-- The outer exposed boundary of `P` coincides with the exposed boundary of
`filledPolyiamond P`. -/
lemma polyiamondOuterBoundary_eq_exposedBoundary_filled (P : Finset TriTile) :
    polyiamondOuterBoundary P = polyiamondExposedBoundary (filledPolyiamond P) := by
  ext ⟨u, w⟩
  rw [mem_polyiamondOuterBoundary, mem_polyiamondExposedBoundary,
    mem_filledPolyiamond, mem_filledPolyiamond, not_not]
  dsimp
  constructor
  · rintro ⟨huP, hwOut, hadj⟩
    exact ⟨fun huOut ↦ notMem_of_mem_polyiamondOuterRegion huOut huP, hwOut, hadj⟩
  · rintro ⟨huNotOut, hwOut, hadj⟩
    refine ⟨?_, hwOut, hadj⟩
    by_contra huP
    have hwP : w ∉ P := notMem_of_mem_polyiamondOuterRegion hwOut
    have hadjC : (polyiamondComplGraph P).Adj ⟨w, hwP⟩ ⟨u, huP⟩ := hadj.symm
    exact huNotOut (mem_polyiamondOuterRegion_of_reachable hadjC.reachable hwOut)

/-- The outer perimeter of `P` equals the perimeter of `filledPolyiamond P`. -/
theorem polyiamondOuterPerimeter_eq_filled (P : Finset TriTile) :
    polyiamondOuterPerimeter P = polyiamondPerimeter (filledPolyiamond P) := by
  rw [polyiamondOuterPerimeter_def, polyiamondPerimeter_def,
    polyiamondOuterBoundary_eq_exposedBoundary_filled]

/-- The hole perimeter of `P` equals the sum of the perimeters of all connected holes of `P`. -/
theorem polyiamondHolePerimeter_eq_sum (P : Finset TriTile) :
    polyiamondHolePerimeter P = ∑ H ∈ polyiamondHoles P, polyiamondPerimeter H := by
  have hpart : polyiamondHoleBoundary P =
      (polyiamondHoles P).biUnion fun H ↦ (polyiamondExposedBoundary H).image Prod.swap := by
    ext ⟨u, w⟩
    rw [mem_polyiamondHoleBoundary, Finset.mem_biUnion]
    dsimp
    constructor
    · rintro ⟨huP, hwHT, hadj⟩
      refine ⟨polyiamondHoleComponent P w, ?_, Finset.mem_image.mpr ⟨(w, u), ?_, rfl⟩⟩
      · rw [polyiamondHoles_def]; exact Finset.mem_image_of_mem _ hwHT
      · rw [mem_polyiamondExposedBoundary]
        refine ⟨mem_polyiamondHoleComponent_self hwHT, fun huH ↦ ?_, hadj.symm⟩
        exact (mem_polyiamondHoleTiles.mp (mem_polyiamondHoleComponent.mp huH).1).1 huP
    · rintro ⟨H, hH, hmem⟩
      rw [Finset.mem_image] at hmem
      obtain ⟨⟨w', u'⟩, hbd, hswap⟩ := hmem
      rw [Prod.swap_prod_mk, Prod.mk.injEq] at hswap
      rcases hswap with ⟨rfl, rfl⟩
      rw [mem_polyiamondExposedBoundary] at hbd
      rcases hbd with ⟨hwH, huH, hadj⟩
      exact ⟨neighbor_mem_of_mem_hole hH hwH (triTileGraph_adj.mp hadj) huH,
        subset_polyiamondHoleTiles_of_mem_polyiamondHoles hH hwH, hadj.symm⟩
  have hdisj : (polyiamondHoles P : Set (Finset TriTile)).PairwiseDisjoint
      fun H ↦ (polyiamondExposedBoundary H).image Prod.swap := by
    intro H₁ hH₁ H₂ hH₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    rw [Finset.mem_image] at he₁ he₂
    obtain ⟨⟨w₁, u₁⟩, h1, rfl⟩ := he₁
    obtain ⟨⟨w₂, u₂⟩, h2, hswap⟩ := he₂
    have hw : w₁ = w₂ := (Prod.mk.inj hswap).2.symm
    exact Finset.disjoint_left.mp (pairwiseDisjoint_polyiamondHoles P hH₁ hH₂ hne)
      (mem_polyiamondExposedBoundary.mp h1).1 (hw ▸ (mem_polyiamondExposedBoundary.mp h2).1)
  rw [polyiamondHolePerimeter_def, hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [polyiamondPerimeter_def, Finset.card_image_of_injective _ Prod.swap_injective]

/-- Automorphism transport of the complement dual graph `polyiamondComplGraph`. -/
def polyiamondComplGraphMapIso (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondComplGraph P ≃g polyiamondComplGraph (P.map e.toEquiv.toEmbedding) where
  toFun u := ⟨e u.1, by
    intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxe⟩; exact u.2 (e.injective hxe ▸ hx)⟩
  invFun v := ⟨e.symm v.1, fun hm ↦
    v.2 (Finset.mem_map.mpr ⟨e.symm v.1, hm, e.apply_symm_apply v.1⟩)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' := e.map_rel_iff

/-- Graph automorphisms of `triTileGraph` transport `polyiamondOuterRegion`. -/
lemma mem_polyiamondOuterRegion_map_iff (e : triTileGraph ≃g triTileGraph)
    (P : Finset TriTile) (t : TriTile) :
    e t ∈ polyiamondOuterRegion (P.map e.toEquiv.toEmbedding) ↔ t ∈ polyiamondOuterRegion P := by
  let φ := polyiamondComplGraphMapIso e P
  constructor
  · rintro ⟨hmem, hinf⟩
    have htP : t ∉ P := fun hm ↦ hmem (Finset.mem_map.mpr ⟨t, hm, rfl⟩)
    refine ⟨htP, ?_⟩
    let C := (polyiamondComplGraph P).connectedComponentMk ⟨t, htP⟩
    have eqv := SimpleGraph.ConnectedComponent.isoEquivSupp φ C
    have hcomp : φ.connectedComponentEquiv C =
        (polyiamondComplGraph (P.map e.toEquiv.toEmbedding)).connectedComponentMk
          ⟨e t, hmem⟩ := rfl
    rw [hcomp] at eqv
    exact Set.infinite_coe_iff.mp ((Equiv.infinite_iff eqv).mpr (Set.infinite_coe_iff.mpr hinf))
  · rintro ⟨htP, hinf⟩
    have hmem : e t ∉ P.map e.toEquiv.toEmbedding := by
      intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxe⟩; exact htP (e.injective hxe ▸ hx)
    refine ⟨hmem, ?_⟩
    let C := (polyiamondComplGraph P).connectedComponentMk ⟨t, htP⟩
    have eqv := SimpleGraph.ConnectedComponent.isoEquivSupp φ C
    have hcomp : φ.connectedComponentEquiv C =
        (polyiamondComplGraph (P.map e.toEquiv.toEmbedding)).connectedComponentMk
          ⟨e t, hmem⟩ := rfl
    rw [hcomp] at eqv
    exact Set.infinite_coe_iff.mp ((Equiv.infinite_iff eqv).mp (Set.infinite_coe_iff.mpr hinf))

/-- Automorphisms of `triTileGraph` commute with `polyiamondHoleTiles`. -/
lemma polyiamondHoleTiles_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondHoleTiles (P.map e.toEquiv.toEmbedding) =
      (polyiamondHoleTiles P).map e.toEquiv.toEmbedding := by
  ext s
  rw [Finset.mem_map, mem_polyiamondHoleTiles]
  constructor
  · rintro ⟨hsP, hsOut⟩
    refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
    rw [mem_polyiamondHoleTiles]
    refine ⟨fun hm ↦ hsP (Finset.mem_map.mpr ⟨e.symm s, hm, e.apply_symm_apply s⟩), fun hm ↦ ?_⟩
    have hm' := (mem_polyiamondOuterRegion_map_iff e P (e.symm s)).mpr hm
    rw [e.apply_symm_apply] at hm'
    exact hsOut hm'
  · rintro ⟨t, ht, rfl⟩
    rw [mem_polyiamondHoleTiles] at ht
    refine ⟨fun hm ↦ ?_, fun hm ↦ ht.2 ((mem_polyiamondOuterRegion_map_iff e P t).mp hm)⟩
    rcases Finset.mem_map.mp hm with ⟨x, hx, hxe⟩
    exact ht.1 (e.injective hxe ▸ hx)

/-- Automorphisms of `triTileGraph` commute with `filledPolyiamond`. -/
lemma filledPolyiamond_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    filledPolyiamond (P.map e.toEquiv.toEmbedding) =
      (filledPolyiamond P).map e.toEquiv.toEmbedding := by
  rw [filledPolyiamond_def, filledPolyiamond_def, polyiamondHoleTiles_map, Finset.map_union]

/-- Automorphisms of `triTileGraph` commute with `polyiamondHoleComponent`. -/
lemma polyiamondHoleComponent_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile)
    (t : TriTile) :
    polyiamondHoleComponent (P.map e.toEquiv.toEmbedding) (e t) =
      (polyiamondHoleComponent P t).map e.toEquiv.toEmbedding := by
  let φ := polyiamondComplGraphMapIso e P
  ext s
  rw [Finset.mem_map, mem_polyiamondHoleComponent]
  constructor
  · rintro ⟨hsHT, het, hsP, hr⟩
    rw [polyiamondHoleTiles_map, Finset.mem_map] at hsHT
    obtain ⟨s', hs', rfl⟩ := hsHT
    refine ⟨s', mem_polyiamondHoleComponent.mpr ⟨hs', ?_, ?_, ?_⟩, rfl⟩
    · exact fun hm ↦ het (Finset.mem_map.mpr ⟨t, hm, rfl⟩)
    · exact (mem_polyiamondHoleTiles.mp hs').1
    · exact φ.reachable_iff.mp hr
  · rintro ⟨s', hs', rfl⟩
    obtain ⟨hs'HT, htP, hs'P, hr⟩ := mem_polyiamondHoleComponent.mp hs'
    refine ⟨polyiamondHoleTiles_map e P ▸ Finset.mem_map_of_mem _ hs'HT, ?_, ?_, ?_⟩
    · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxe⟩; exact htP (e.injective hxe ▸ hx)
    · intro hm; rcases Finset.mem_map.mp hm with ⟨x, hx, hxe⟩; exact hs'P (e.injective hxe ▸ hx)
    · exact φ.reachable_iff.mpr hr

/-- Automorphisms of `triTileGraph` preserve `polyiamondNumHoles`. -/
theorem polyiamondNumHoles_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondNumHoles (P.map e.toEquiv.toEmbedding) = polyiamondNumHoles P := by
  have himg : polyiamondHoles (P.map e.toEquiv.toEmbedding) =
      (polyiamondHoles P).image (Finset.map e.toEquiv.toEmbedding) := by
    ext H
    rw [polyiamondHoles_def, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [polyiamondHoleTiles_map, Finset.mem_map] at hs
      obtain ⟨t, ht, rfl⟩ := hs
      refine ⟨polyiamondHoleComponent P t, ?_, (polyiamondHoleComponent_map e P t).symm⟩
      rw [polyiamondHoles_def]
      exact Finset.mem_image_of_mem _ ht
    · rintro ⟨H', hH', rfl⟩
      rw [polyiamondHoles_def, Finset.mem_image] at hH'
      obtain ⟨t, ht, rfl⟩ := hH'
      refine ⟨e t, ?_, polyiamondHoleComponent_map e P t⟩
      rw [polyiamondHoleTiles_map]
      exact Finset.mem_map_of_mem _ ht
  rw [polyiamondNumHoles_def, polyiamondNumHoles_def, himg]
  exact Finset.card_image_of_injective _ (Finset.map_injective e.toEquiv.toEmbedding)

/-- Automorphisms of `triTileGraph` preserve `polyiamondOuterPerimeter`. -/
theorem polyiamondOuterPerimeter_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondOuterPerimeter (P.map e.toEquiv.toEmbedding) = polyiamondOuterPerimeter P := by
  rw [polyiamondOuterPerimeter_eq_filled, polyiamondOuterPerimeter_eq_filled,
    filledPolyiamond_map, polyiamondPerimeter_map]

/-- Automorphisms of `triTileGraph` preserve `polyiamondHolePerimeter`. -/
theorem polyiamondHolePerimeter_map (e : triTileGraph ≃g triTileGraph) (P : Finset TriTile) :
    polyiamondHolePerimeter (P.map e.toEquiv.toEmbedding) = polyiamondHolePerimeter P := by
  have h1 := polyiamondPerimeter_eq_outer_add_hole (P.map e.toEquiv.toEmbedding)
  have h2 := polyiamondPerimeter_eq_outer_add_hole P
  rw [polyiamondPerimeter_map, polyiamondOuterPerimeter_map] at h1
  omega

end FilledAndPerimeter

section IsolatedHolesAndBenchmarks

/-- **Isolated Surrounded Holes Characterization**: if `P` and `Q` are disjoint tile sets such
that the complement `(P ∪ Q)ᶜ` is connected and every `q ∈ Q` has all three lattice neighbors in
`P`, then the holes of `P` are precisely the singletons `{q}` for `q ∈ Q`. -/
theorem polyiamondHoles_of_surrounded_isolated {P Q : Finset TriTile}
    (hdisj : Disjoint P Q) (hconn : (polyiamondComplGraph (P ∪ Q)).Connected)
    (hsurr : ∀ q ∈ Q, triTileNeighbors q ⊆ P) :
    polyiamondOuterRegion P = ((P ∪ Q : Finset TriTile) : Set TriTile)ᶜ ∧
    polyiamondHoleTiles P = Q ∧
    polyiamondHoles P = Q.image singleton ∧
    polyiamondNumHoles P = Q.card ∧
    (∀ H ∈ polyiamondHoles P, H.card = 1) ∧
    filledPolyiamond P = P ∪ Q ∧
    polyiamondOuterPerimeter P = polyiamondPerimeter (P ∪ Q) ∧
    polyiamondHolePerimeter P = 3 * Q.card := by
  have hq_iso : ∀ {q : TriTile} (hq : q ∈ Q) (hqP : q ∉ P) {s : {t : TriTile // t ∉ P}},
      (polyiamondComplGraph P).Reachable ⟨q, hqP⟩ s → s = ⟨q, hqP⟩ := by
    intro q hq hqP s ⟨p⟩
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ => exact absurd (hsurr q hq (triTileGraph_adj.mp hadj)) w.2
  have hq_not_out : ∀ q ∈ Q, q ∉ polyiamondOuterRegion P := by
    intro q hq ⟨hqP, hinf⟩
    have hsub : (((polyiamondComplGraph P).connectedComponentMk ⟨q, hqP⟩).supp) ⊆
        ({⟨q, hqP⟩} : Set {t : TriTile // t ∉ P}) := by
      intro s hs
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hs
      exact Set.mem_singleton_iff.mpr (hq_iso hq hqP hs.symm)
    exact hinf ((Set.finite_singleton _).subset hsub)
  have hout : polyiamondOuterRegion P = ((P ∪ Q : Finset TriTile) : Set TriTile)ᶜ := by
    ext t
    rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union, not_or]
    constructor
    · intro ht; exact ⟨notMem_of_mem_polyiamondOuterRegion ht, fun hq ↦ hq_not_out t hq ht⟩
    · rintro ⟨htP, htQ⟩
      obtain ⟨R, hPQR⟩ := exists_subset_hexPolyiamond (P ∪ Q)
      have hPR : P ⊆ hexPolyiamond R := Finset.subset_union_left.trans hPQR
      have htPQ : t ∉ P ∪ Q := fun h ↦ (Finset.mem_union.mp h).elim htP htQ
      have hRPQ : (⟨R, R, true⟩ : TriTile) ∉ P ∪ Q :=
        fun h ↦ notMem_hexPolyiamond_base R (hPQR h)
      exact (mem_polyiamondOuterRegion_iff_reachable hPR).mpr
        ⟨htP, (hconn ⟨t, htPQ⟩ ⟨⟨R, R, true⟩, hRPQ⟩).map
          (complHomOfSubset Finset.subset_union_left)⟩
  have hht : polyiamondHoleTiles P = Q := by
    ext t
    rw [mem_polyiamondHoleTiles, hout, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
      not_not]
    exact ⟨fun ⟨htP, h⟩ ↦ h.resolve_left htP,
      fun htQ ↦ ⟨Finset.disjoint_right.mp hdisj htQ, Or.inr htQ⟩⟩
  have hcomp : ∀ q ∈ Q, polyiamondHoleComponent P q = {q} := by
    intro q hqQ
    have hqP : q ∉ P := Finset.disjoint_right.mp hdisj hqQ
    ext s
    rw [mem_polyiamondHoleComponent, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hsP, hqs⟩; exact congrArg Subtype.val (hq_iso hqQ hqP hqs)
    · rintro rfl; exact ⟨hht ▸ hqQ, hqP, hqP, SimpleGraph.Reachable.refl _⟩
  have hholes : polyiamondHoles P = Q.image singleton := by
    rw [polyiamondHoles_def, hht]
    exact Finset.image_congr fun q hqQ ↦ hcomp q hqQ
  have hnum : polyiamondNumHoles P = Q.card := by
    rw [polyiamondNumHoles_def, hholes]
    exact Finset.card_image_of_injective Q Finset.singleton_injective
  have hcard1 : ∀ H ∈ polyiamondHoles P, H.card = 1 := by
    intro H hH; rw [hholes, Finset.mem_image] at hH
    obtain ⟨q, _, rfl⟩ := hH; exact Finset.card_singleton q
  have hfilled : filledPolyiamond P = P ∪ Q := by rw [filledPolyiamond_def, hht]
  have houtP : polyiamondOuterPerimeter P = polyiamondPerimeter (P ∪ Q) := by
    rw [polyiamondOuterPerimeter_eq_filled, hfilled]
  have hholeP : polyiamondHolePerimeter P = 3 * Q.card := by
    rw [polyiamondHolePerimeter_eq_sum, hholes,
      Finset.sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    calc ∑ q ∈ Q, polyiamondPerimeter {q}
        = ∑ _q ∈ Q, 3 := Finset.sum_congr rfl fun q _ ↦ polyiamondPerimeter_singleton q
      _ = 3 * Q.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨hout, hht, hholes, hnum, hcard1, hfilled, houtP, hholeP⟩

/-- Every regular hexagon $\mathrm{Hex}_k$ has $0$ holes. -/
theorem polyiamondNumHoles_hexPolyiamond (k : ℕ) :
    polyiamondNumHoles (hexPolyiamond k) = 0 := by
  have hconn : (polyiamondComplGraph (hexPolyiamond k ∪ ∅)).Connected := by
    rw [Finset.union_empty]; exact hexCompl_connected k
  have h := polyiamondHoles_of_surrounded_isolated (P := hexPolyiamond k) (Q := ∅)
    (Finset.disjoint_empty_right _) hconn (fun q hq ↦ absurd hq (Finset.notMem_empty q))
  simpa using h.2.2.2.1

private lemma hex2_ring_reach {x y : {t : TriTile // t ∈ hexPolyiamond 2 \ {⟨0, 0, true⟩}}}
    (hx : x.1 ∈ ({⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} : Finset TriTile))
    (hy : y.1 ∈ ({⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} : Finset TriTile)) :
    (polyiamondGraph (hexPolyiamond 2 \ {⟨0, 0, true⟩})).Reachable x y := by
  let P := hexPolyiamond 2 \ {⟨0, 0, true⟩}
  let G := polyiamondGraph P
  have hp0 : (⟨-1, 0, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hp1 : (⟨-1, -1, true⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hp2 : (⟨-1, -1, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hp3 : (⟨0, -1, true⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hp4 : (⟨0, 0, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hq1 : (⟨-1, 0, true⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hq2 : (⟨-1, 1, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hq3 : (⟨0, 1, true⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have hq4 : (⟨0, 1, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  let base : P := ⟨⟨-1, 0, false⟩, hp0⟩
  have h04 : G.Reachable base ⟨⟨0, 0, false⟩, hp4⟩ :=
    (show G.Adj base ⟨⟨-1, -1, true⟩, hp1⟩ by simp [G, base]).reachable.trans <|
      (show G.Adj ⟨⟨-1, -1, true⟩, hp1⟩ ⟨⟨-1, -1, false⟩, hp2⟩ by simp [G]).reachable.trans <|
      (show G.Adj ⟨⟨-1, -1, false⟩, hp2⟩ ⟨⟨0, -1, true⟩, hp3⟩ by simp [G]).reachable.trans
      (show G.Adj ⟨⟨0, -1, true⟩, hp3⟩ ⟨⟨0, 0, false⟩, hp4⟩ by simp [G]).reachable
  have h0q : G.Reachable base ⟨⟨0, 1, false⟩, hq4⟩ :=
    (show G.Adj base ⟨⟨-1, 0, true⟩, hq1⟩ by simp [G, base]).reachable.trans <|
      (show G.Adj ⟨⟨-1, 0, true⟩, hq1⟩ ⟨⟨-1, 1, false⟩, hq2⟩ by simp [G]).reachable.trans <|
      (show G.Adj ⟨⟨-1, 1, false⟩, hq2⟩ ⟨⟨0, 1, true⟩, hq3⟩ by simp [G]).reachable.trans
      (show G.Adj ⟨⟨0, 1, true⟩, hq3⟩ ⟨⟨0, 1, false⟩, hq4⟩ by simp [G]).reachable
  have to_base : ∀ z : P,
      z.1 ∈ ({⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} : Finset TriTile) →
      G.Reachable z base := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h
    · rw [show z = base from Subtype.ext h]
    · rw [show z = ⟨⟨0, 1, false⟩, hq4⟩ from Subtype.ext h]; exact h0q.symm
    · rw [show z = ⟨⟨0, 0, false⟩, hp4⟩ from Subtype.ext h]; exact h04.symm
  exact (to_base x hx).trans (to_base y hy).symm

/-- The punctured regular hexagon `hexPolyiamond 2 \ {⟨0, 0, true⟩}` is a connected polyiamond. -/
theorem isPolyiamond_hexPolyiamond_two_sdiff_origin :
    IsPolyiamond (hexPolyiamond 2 \ {⟨0, 0, true⟩}) := by
  let P := hexPolyiamond 2 \ {⟨0, 0, true⟩}
  have hne : (⟨0, 0, false⟩ : TriTile) ∈ P := by simp [P, mem_hexPolyiamond]
  have : Nonempty P := ⟨⟨⟨0, 0, false⟩, hne⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hnb : triTileNeighbors ⟨0, 0, true⟩ =
      {⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} := by simp
  have bypass : ∀ n : ℕ, ∀ (a b : hexPolyiamond 2),
      ∀ ha : a.1 ∈ P, ∀ hb : b.1 ∈ P,
      ∀ w : (polyiamondGraph (hexPolyiamond 2)).Walk a b, w.length ≤ n →
      (polyiamondGraph P).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb w hw
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons _ _ => simp at hw
    | succ m ih =>
      intro a b ha hb w hw
      cases w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hadj w' =>
        by_cases hc : c.1 = ⟨0, 0, true⟩
        · cases w' with
          | nil => exact absurd (Finset.mem_singleton.mpr hc) (Finset.mem_sdiff.mp hb).2
          | @cons _ d _ hadj' w'' =>
            have hd_ne : d.1 ≠ ⟨0, 0, true⟩ := fun hd ↦ by
              have hlo : triTileGraph.Adj c.1 d.1 := hadj'
              rw [hc, hd] at hlo
              exact triTileAdj_irrefl _ hlo
            have hdP : d.1 ∈ P := Finset.mem_sdiff.mpr ⟨d.2, Finset.notMem_singleton.mpr hd_ne⟩
            have ha_nb : a.1 ∈ ({⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} :
                Finset TriTile) := by
              rw [← hnb, ← triTileGraph_adj]; exact hc ▸ hadj.symm
            have hd_nb : d.1 ∈ ({⟨-1, 0, false⟩, ⟨0, 1, false⟩, ⟨0, 0, false⟩} :
                Finset TriTile) := by
              rw [← hnb, ← triTileGraph_adj]; exact hc ▸ hadj'
            have hlen : w''.length ≤ m := by
              simp only [SimpleGraph.Walk.length_cons] at hw; omega
            exact (hex2_ring_reach ha_nb hd_nb).trans (ih d b hdP hb w'' hlen)
        · have hcP : c.1 ∈ P := Finset.mem_sdiff.mpr ⟨c.2, Finset.notMem_singleton.mpr hc⟩
          have hadjP : (polyiamondGraph P).Adj ⟨a.1, ha⟩ ⟨c.1, hcP⟩ := hadj
          have hlen : w'.length ≤ m := by
            simp only [SimpleGraph.Walk.length_cons] at hw; omega
          exact hadjP.reachable.trans (ih c b hcP hb w' hlen)
  obtain ⟨w⟩ := (isPolyiamond_hexPolyiamond (k := 2) (by omega)).preconnected
    ⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩ ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩
  exact bypass w.length _ _ u.2 v.2 w le_rfl

/-- Non-vacuity witness: `hexPolyiamond 2 \ {⟨0, 0, true⟩}` has exactly $1$ hole of area $1$,
hole perimeter $3$, and outer perimeter $12$. -/
theorem polyiamondHoles_hexPolyiamond_two_sdiff_origin :
    let P := hexPolyiamond 2 \ {⟨0, 0, true⟩}
    polyiamondNumHoles P = 1 ∧
    polyiamondHoles P = {{⟨0, 0, true⟩}} ∧
    (∀ H ∈ polyiamondHoles P, H.card = 1) ∧
    polyiamondHolePerimeter P = 3 ∧
    polyiamondOuterPerimeter P = 12 := by
  intro P
  let Q : Finset TriTile := {⟨0, 0, true⟩}
  have horig : (⟨0, 0, true⟩ : TriTile) ∈ hexPolyiamond 2 := by simp [mem_hexPolyiamond]
  have hPUQ : P ∪ Q = hexPolyiamond 2 :=
    Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr horig)
  have hdisj : Disjoint P Q := Finset.sdiff_disjoint
  have hconn : (polyiamondComplGraph (P ∪ Q)).Connected := by
    rw [hPUQ]; exact hexCompl_connected 2
  have hsurr : ∀ q ∈ Q, triTileNeighbors q ⊆ P := by
    intro q hq x hx
    rw [Finset.mem_singleton.mp hq, triTileNeighbors_up] at hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [mem_hexPolyiamond]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
  obtain ⟨_, _, hholes, hnum, hcard1, _, houtP, hholeP⟩ :=
    polyiamondHoles_of_surrounded_isolated hdisj hconn hsurr
  have hperim : polyiamondPerimeter (P ∪ Q) = 12 := by
    rw [hPUQ, polyiamondPerimeter_hexPolyiamond 2]
  exact ⟨by simpa [Q] using hnum, by simpa [Q] using hholes, hcard1,
    by simpa [Q] using hholeP, houtP.trans hperim⟩

end IsolatedHolesAndBenchmarks

end Combinatorics.Grid
