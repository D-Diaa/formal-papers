module

public import PaperLib.Combinatorics.SimpleGraph.NormalGraph.StarCover

/-!
# Odd-Cycle Non-Normality, Induced Star Coverings, and Private Digraphs

This module applies star coverings and out-section leaf independence to establish the non-normality
of `C₅`, `C₇`, and `C₇ᶜ`, proves closure of star coverings under restriction to star-closed induced
subgraphs, and defines private-neighbor sets and private directed graphs over ordered tuples of
pairwise disjoint vertex blocks under standard Lean axioms.

## Main definitions

* `PaperLib.SimpleGraph.privateNeighbors`: Private neighbors of `v ∈ Q i` outside `⋃ j, Q j` with
  respect to the prefix blocks `⋃ j ≤ i, Q j`.
* `PaperLib.SimpleGraph.privateDigraph` and `PaperLib.SimpleGraph.IsPrivateOutSection`: The
  directed graph `Q*` on `⋃ i, Q i` induced by private-neighbor adjacencies and its single-root
  out-section predicate.

## Main results

* `PaperLib.SimpleGraph.not_isNormal_cycleGraph_five`,
  `PaperLib.SimpleGraph.not_isNormal_cycleGraph_seven`, and
  `PaperLib.SimpleGraph.not_isNormal_compl_cycleGraph_seven`: `C₅`, `C₇`, and `C₇ᶜ` are not
  normal.
* `PaperLib.SimpleGraph.IsStarCovering.induce_compl_biUnion_starVerts`: Restricting a star
  covering `(𝒞, 𝒮)` and star decomposition `D` to `(⋃ x ∈ R, D.starVerts x)ᶜ` (`R ⊆ D.centers`)
  yields a star covering and star decomposition of the induced subgraph.
* `PaperLib.SimpleGraph.pairwiseDisjoint_privateNeighbors` and
  `PaperLib.SimpleGraph.privateDigraph_lt_of_adj`: Disjointness of private-neighbor sets and
  strict block-index monotonicity of private digraph arcs.

## References

* C. De Simone and J. Körner, *On the odd cycles of normal graphs*, Discrete Appl. Math.
  **94** (1999), no. 1--3, 161--169, doi:10.1016/s0166-218x(99)00018-9.
* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. **2** (1972),
  no. 3, 253--267, doi:10.1016/0012-365x(72)90006-4.
* A. K. Wagler, *The Normal Graph Conjecture is True for Circulants*, in *Trends in Mathematics*,
  Birkhäuser Basel, 2006, 365--374, doi:10.1007/978-3-7643-7400-6_29.
* L. Lovász, *Combinatorial Problems and Exercises*, AMS Chelsea Publishing, 2007,
  doi:10.1090/chel/361.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics, Springer, 2025,
  doi:10.1007/978-3-662-70107-2.
-/

public section

open scoped Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section StarDecomposition

variable {V : Type*}

/-! ### Odd-cycle non-normality (`C₅`, `C₇`, `C₇ᶜ`) via star coverings and out-sections -/

private lemma ncard_biUnion_le_mul_of_le {α : Type*} [Finite α]
    (s : Set α) (f : α → Set α) (hd : s.PairwiseDisjoint f)
    {B : ℕ} (hB : ∀ x ∈ s, (f x).ncard ≤ B) :
    (⋃ x ∈ s, f x).ncard ≤ B * s.ncard := by
  classical
  cases nonempty_fintype α
  have heq : (⋃ x ∈ s, f x).toFinset = s.toFinset.biUnion (fun x ↦ (f x).toFinset) := by
    ext y; simp
  rw [Set.ncard_eq_toFinset_card', heq, Finset.card_biUnion]
  · calc
      ∑ x ∈ s.toFinset, (f x).toFinset.card
        ≤ ∑ _x ∈ s.toFinset, B := Finset.sum_le_sum fun x hx ↦ by
          rw [← Set.ncard_eq_toFinset_card']
          exact hB x (Set.mem_toFinset.mp hx)
      _ = B * s.ncard := by simp [Set.ncard_eq_toFinset_card', mul_comm]
  · intro x hx y hy hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact Set.disjoint_left.mp (hd (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) hne)
      (Set.mem_toFinset.mp hzx) (Set.mem_toFinset.mp hzy)

private lemma ncard_neighborSet_cycleGraph_add_three {n : ℕ} (v : Fin (n + 3)) :
    ((cycleGraph (n + 3)).neighborSet v).ncard = 2 := by
  classical
  rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, ← degree, cycleGraph_degree_three_le]

/-- The 5-cycle `cycleGraph 5` is not normal: any normal covering reduces to at most
`α(C₅) = 2` disjoint stars of size `2` or `3`, forming a 2-star out-section whose `3` leaves
cannot be independent. -/
@[simp]
theorem not_isNormal_cycleGraph_five : ¬ IsNormal (cycleGraph 5) := by
  intro hN
  obtain ⟨𝒞, 𝒮, D, hStar, hD, hcardQ⟩ :=
    hN.exists_isStarCovering_of_cliqueFree_three (cliqueFree_three_cycleGraph (by decide))
  have halpha : (cycleGraph 5).indepNum ≤ 2 := indepNum_cycleGraph_le (by decide)
  have hQ2 : D.centers.ncard ≤ 2 := hcardQ.trans halpha
  have hleaves_le2 : ∀ x ∈ D.centers, (D.leaves x).ncard ≤ 2 := by
    intro x hx
    have hsub : D.leaves x ⊆ (cycleGraph 5).neighborSet x := fun y hy ↦
      hStar.starCoverGraph_le (D.adj_of_mem_leaves hx hy)
    calc
      (D.leaves x).ncard ≤ ((cycleGraph 5).neighborSet x).ncard := Set.ncard_le_ncard hsub
      _ = 2 := ncard_neighborSet_cycleGraph_add_three x
  let L := ⋃ x ∈ D.centers, D.leaves x
  have hsum5 : D.centers.ncard + L.ncard = 5 := by
    rw [← Set.ncard_union_eq D.disjoint_centers_biUnion_leaves, D.centers_union_biUnion_leaves]
    simp
  have hL_le : L.ncard ≤ 2 * D.centers.ncard :=
    ncard_biUnion_le_mul_of_le D.centers D.leaves D.pairwiseDisjoint_leaves hleaves_le2
  have hQ_eq2 : D.centers.ncard = 2 := by omega
  have hL_eq3 : L.ncard = 3 := by omega
  rcases Set.ncard_eq_two.mp hQ_eq2 with ⟨a, b, hab, hQab⟩
  have hsumL : (D.leaves a).ncard + (D.leaves b).ncard = 3 := by
    have hLb : L = D.leaves a ∪ D.leaves b := by ext z; simp [L, hQab]
    rw [← hL_eq3, hLb, Set.ncard_union_eq
      (D.pairwiseDisjoint_leaves (hQab ▸ by simp) (hQab ▸ by simp) hab)]
  have ha2_or_hb2 :
      ∃ x₀ x₁ : Fin 5, x₀ ≠ x₁ ∧ D.centers = {x₀, x₁} ∧ (D.leaves x₀).ncard = 2 := by
    have ha_le := hleaves_le2 a (hQab ▸ by simp)
    have hb_le := hleaves_le2 b (hQab ▸ by simp)
    by_cases ha2 : (D.leaves a).ncard = 2
    · exact ⟨a, b, hab, hQab, ha2⟩
    · exact ⟨b, a, hab.symm, Set.pair_comm a b ▸ hQab, by omega⟩
  rcases ha2_or_hb2 with ⟨x₀, x₁, hx01, hQeq, hx₀2⟩
  have hx₀_mem : x₀ ∈ D.centers := hQeq ▸ Set.mem_insert x₀ _
  have hx₁_mem : x₁ ∈ D.centers := hQeq ▸ Set.mem_insert_of_mem x₀ rfl
  have hx₀_eq_nb : D.leaves x₀ = (cycleGraph 5).neighborSet x₀ := by
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) (fun y hy ↦
      hStar.starCoverGraph_le (D.adj_of_mem_leaves hx₀_mem hy)) ?_
    rw [← ((cycleGraph 5).neighborSet x₀).toFinite.cast_ncard_eq,
      ← (D.leaves x₀).toFinite.cast_ncard_eq, hx₀2]
    have hnb2 : ((cycleGraph 5).neighborSet x₀).ncard = 2 :=
      ncard_neighborSet_cycleGraph_add_three x₀
    rw [hnb2]
  have hx₁_not_star : x₁ ∉ insert x₀ ((cycleGraph 5).neighborSet x₀) := by
    rw [← hx₀_eq_nb]
    exact Set.disjoint_left.mp (D.pairwiseDisjoint_starVerts hx₁_mem hx₀_mem hx01.symm)
      (Set.mem_insert x₁ _)
  have hex_adj : ∃ w ∈ D.leaves x₀, (cycleGraph 5).Adj w x₁ := by
    rw [hx₀_eq_nb]
    have hdec : ∀ u v : Fin 5, v ≠ u → ¬ (cycleGraph 5).Adj u v →
        ∃ w : Fin 5, (cycleGraph 5).Adj u w ∧ (cycleGraph 5).Adj w v := by decide
    exact hdec x₀ x₁ hx01.symm fun h ↦ hx₁_not_star (Or.inr h)
  let DG := D.ofLE hStar.starCoverGraph_le
  have hout : DG.IsOutSection D.centers := by
    rw [StarDecomposition.isOutSection_def]
    refine ⟨Set.Subset.rfl, x₀, hx₀_mem, fun x hx ↦ ?_⟩
    rw [hQeq] at hx
    rcases hx with rfl | hx1
    · exact Relation.ReflTransGen.refl
    · rw [Set.mem_singleton_iff.mp hx1]
      refine Relation.ReflTransGen.single ?_
      rw [StarDecomposition.digraph_adj]
      exact ⟨hx₀_mem, hx₁_mem, hx01, hex_adj⟩
  have hindL : (cycleGraph 5).IsIndepSet L :=
    hStar.isIndepSet_biUnion_leaves_of_isOutSection hD hout
  classical
  have hLcard_le : L.toFinset.card ≤ 2 := by
    have h2 := two_mul_card_le_of_isIndepSet_cycleGraph (by decide : 3 ≤ 5)
      (S := L.toFinset) (by simpa using hindL)
    omega
  rw [← Set.ncard_eq_toFinset_card', hL_eq3] at hLcard_le
  omega

/-- The 7-cycle `cycleGraph 7` is not normal: any star covering has `3` stars of sizes `(3, 2, 2)`,
forcing an independent set in `𝒮` of size at least `4 > 3 = α(C₇)`. -/
@[simp]
theorem not_isNormal_cycleGraph_seven : ¬ IsNormal (cycleGraph 7) := by
  intro hN
  obtain ⟨𝒞, 𝒮, D, hStar, hD, hcardQ⟩ :=
    hN.exists_isStarCovering_of_cliqueFree_three (cliqueFree_three_cycleGraph (by decide))
  rcases (isStarCovering_def (cycleGraph 7) 𝒞 𝒮).mp hStar with ⟨hNC, _, _, _⟩
  rcases (isNormalCovering_def (cycleGraph 7) 𝒞 𝒮).mp hNC with ⟨_, uS, _, hind, hinter⟩
  have halpha : (cycleGraph 7).indepNum ≤ 3 := indepNum_cycleGraph_le (by decide)
  have hQ3 : D.centers.ncard ≤ 3 := hcardQ.trans halpha
  have hadj_succ : ∀ x : Fin 7, x ≠ x + 1 ∧ (cycleGraph 7).Adj x (x + 1) := by decide
  have hleaves_pos : ∀ x ∈ D.centers, 1 ≤ (D.leaves x).ncard := by
    intro x hx
    by_contra! h0
    have hempty : D.leaves x = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.lt_one_iff.mp h0)
    have hsing : {x} ∈ 𝒞 := hStar.singleton_mem_of_leaves_eq_empty hD hx hempty
    rcases Set.mem_sUnion.mp (uS ▸ Set.mem_univ (x + 1)) with ⟨S, hSm, hx1S⟩
    rcases hinter {x} hsing S hSm with ⟨z, hzC, hzS⟩
    rw [Set.mem_singleton_iff.mp hzC] at hzS
    exact hind S hSm hzS hx1S (hadj_succ x).1 (hadj_succ x).2
  have hleaves_le2 : ∀ x ∈ D.centers, (D.leaves x).ncard ≤ 2 := by
    intro x hx
    have hsub : D.leaves x ⊆ (cycleGraph 7).neighborSet x := fun y hy ↦
      hStar.starCoverGraph_le (D.adj_of_mem_leaves hx hy)
    calc
      (D.leaves x).ncard ≤ ((cycleGraph 7).neighborSet x).ncard := Set.ncard_le_ncard hsub
      _ = 2 := ncard_neighborSet_cycleGraph_add_three x
  let L := ⋃ x ∈ D.centers, D.leaves x
  have hsum7 : D.centers.ncard + L.ncard = 7 := by
    rw [← Set.ncard_union_eq D.disjoint_centers_biUnion_leaves, D.centers_union_biUnion_leaves]
    simp
  have hex_x₀ : ∃ x₀ ∈ D.centers, (D.leaves x₀).ncard = 2 := by
    by_contra! hall1
    have hle3 : L.ncard ≤ 1 * D.centers.ncard :=
      ncard_biUnion_le_mul_of_le D.centers D.leaves D.pairwiseDisjoint_leaves fun x hx ↦ by
        have := hleaves_le2 x hx
        have := hall1 x hx
        omega
    omega
  rcases hex_x₀ with ⟨x₀, hx₀_mem, hx₀2⟩
  have hx₀_eq_nb : D.leaves x₀ = (cycleGraph 7).neighborSet x₀ := by
    refine Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) (fun y hy ↦
      hStar.starCoverGraph_le (D.adj_of_mem_leaves hx₀_mem hy)) ?_
    rw [← ((cycleGraph 7).neighborSet x₀).toFinite.cast_ncard_eq,
      ← (D.leaves x₀).toFinite.cast_ncard_eq, hx₀2]
    have hnb2 : ((cycleGraph 7).neighborSet x₀).ncard = 2 :=
      ncard_neighborSet_cycleGraph_add_three x₀
    rw [hnb2]
  have hrem_stars : {x₀ + 2, x₀ + 3} ∈ 𝒞 ∧ {x₀ + 4, x₀ + 5} ∈ 𝒞 := by
    have hrem_mem : ∀ v : Fin 7, v ∉ insert x₀ ((cycleGraph 7).neighborSet x₀) →
        ∃ w : Fin 7, w ∉ insert x₀ ((cycleGraph 7).neighborSet x₀) ∧
          (cycleGraph 7).Adj v w ∧ {v, w} ∈ 𝒞 := by
      intro v hv_not
      rw [← hx₀_eq_nb, ← StarDecomposition.starVerts_def] at hv_not
      rcases D.exists_unique_center_starVerts v with ⟨c, hc, hvc⟩
      have hcx₀ : c ≠ x₀ := fun h ↦ hv_not (h ▸ hvc)
      rw [StarDecomposition.starVerts_def] at hvc
      rcases hvc with rfl | hvl
      · obtain ⟨y, hy⟩ : (D.leaves v).Nonempty :=
          (Set.ncard_pos (Set.toFinite _)).mp (hleaves_pos v hc)
        have hpair : {v, y} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hc hy
        have hadj : (cycleGraph 7).Adj v y :=
          hStar.starCoverGraph_le (D.adj_of_mem_leaves hc hy)
        have hy_not : y ∉ D.starVerts x₀ := by
          rw [StarDecomposition.starVerts_def]
          exact Set.disjoint_left.mp (D.pairwiseDisjoint_starVerts hc hx₀_mem hcx₀) (Or.inr hy)
        exact ⟨y, by simpa [StarDecomposition.starVerts_def, hx₀_eq_nb] using hy_not, hadj, hpair⟩
      · have hpair : {v, c} ∈ 𝒞 := Set.pair_comm c v ▸ D.pair_mem_of_mem_leaves hD hc hvl
        have hadj : (cycleGraph 7).Adj v c :=
          (hStar.starCoverGraph_le (D.adj_of_mem_leaves hc hvl)).symm
        have hc_not : c ∉ D.starVerts x₀ := by
          rw [StarDecomposition.starVerts_def]
          exact Set.disjoint_left.mp (D.pairwiseDisjoint_starVerts hc hx₀_mem hcx₀)
            (Set.mem_insert c _)
        exact ⟨c, by simpa [StarDecomposition.starVerts_def, hx₀_eq_nb] using hc_not, hadj, hpair⟩
    have h2_not : x₀ + 2 ∉ insert x₀ ((cycleGraph 7).neighborSet x₀) :=
      (by decide : ∀ u : Fin 7, u + 2 ∉ insert u ((cycleGraph 7).neighborSet u)) x₀
    have h5_not : x₀ + 5 ∉ insert x₀ ((cycleGraph 7).neighborSet x₀) :=
      (by decide : ∀ u : Fin 7, u + 5 ∉ insert u ((cycleGraph 7).neighborSet u)) x₀
    rcases hrem_mem (x₀ + 2) h2_not with ⟨w₂, hw₂_not, hw₂_adj, hw₂_mem⟩
    rcases hrem_mem (x₀ + 5) h5_not with ⟨w₅, hw₅_not, hw₅_adj, hw₅_mem⟩
    have hw₂_eq : w₂ = x₀ + 3 :=
      (by decide : ∀ u w : Fin 7, w ∉ insert u ((cycleGraph 7).neighborSet u) →
        (cycleGraph 7).Adj (u + 2) w → w = u + 3) x₀ w₂ hw₂_not hw₂_adj
    have hw₅_eq : w₅ = x₀ + 4 :=
      (by decide : ∀ u w : Fin 7, w ∉ insert u ((cycleGraph 7).neighborSet u) →
        (cycleGraph 7).Adj (u + 5) w → w = u + 4) x₀ w₅ hw₅_not hw₅_adj
    rw [hw₂_eq] at hw₂_mem
    rw [hw₅_eq, Set.pair_comm] at hw₅_mem
    exact ⟨hw₂_mem, hw₅_mem⟩
  rcases Set.mem_sUnion.mp (uS ▸ Set.mem_univ (x₀ + 6)) with ⟨S, hSm, hx6S⟩
  have hInd : (cycleGraph 7).IsIndepSet S := hind S hSm
  have h60 : ∀ u : Fin 7, u + 6 ≠ u ∧ (cycleGraph 7).Adj (u + 6) u := by decide
  have h65 : ∀ u : Fin 7, u + 6 ≠ u + 5 ∧ (cycleGraph 7).Adj (u + 6) (u + 5) := by decide
  have hx0_notS : x₀ ∉ S := fun hx0S ↦ hInd hx6S hx0S (h60 x₀).1 (h60 x₀).2
  have hx5_notS : x₀ + 5 ∉ S := fun hx5S ↦ hInd hx6S hx5S (h65 x₀).1 (h65 x₀).2
  have hx1_leaf : x₀ + 1 ∈ D.leaves x₀ := by
    rw [hx₀_eq_nb]
    exact (hadj_succ x₀).2
  have hp01 : {x₀, x₀ + 1} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hx₀_mem hx1_leaf
  rcases hinter {x₀, x₀ + 1} hp01 S hSm with ⟨z₁, hz₁C, hz₁S⟩
  have hx1S : x₀ + 1 ∈ S := by
    rcases hz₁C with rfl | h1
    · exact (hx0_notS hz₁S).elim
    · rwa [Set.mem_singleton_iff.mp h1] at hz₁S
  rcases hinter {x₀ + 4, x₀ + 5} hrem_stars.2 S hSm with ⟨z₄, hz₄C, hz₄S⟩
  have hx4S : x₀ + 4 ∈ S := by
    rcases hz₄C with rfl | h5
    · exact hz₄S
    · exact (hx5_notS ((Set.mem_singleton_iff.mp h5) ▸ hz₄S)).elim
  rcases hinter {x₀ + 2, x₀ + 3} hrem_stars.1 S hSm with ⟨z₂, hz₂C, hz₂S⟩
  classical
  have h4_le : 4 ≤ S.toFinset.card := by
    have h4a : ∀ u : Fin 7, ({u + 6, u + 1, u + 4, u + 2} : Finset (Fin 7)).card = 4 := by decide
    have h4b : ∀ u : Fin 7, ({u + 6, u + 1, u + 4, u + 3} : Finset (Fin 7)).card = 4 := by decide
    have h4eq : ({x₀ + 6, x₀ + 1, x₀ + 4, z₂} : Finset (Fin 7)).card = 4 := by
      rcases hz₂C with rfl | h3
      · exact h4a x₀
      · rw [Set.mem_singleton_iff.mp h3]; exact h4b x₀
    calc
      4 = ({x₀ + 6, x₀ + 1, x₀ + 4, z₂} : Finset (Fin 7)).card := h4eq.symm
      _ ≤ S.toFinset.card := Finset.card_le_card fun t ht ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rw [Set.mem_toFinset]
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hS_le3 : S.toFinset.card ≤ 3 := by
    have h2 := two_mul_card_le_of_isIndepSet_cycleGraph (by decide : 3 ≤ 7)
      (S := S.toFinset) (by simpa using hInd)
    omega
  omega

/-- The complement `(cycleGraph 7)ᶜ` of the 7-cycle is not normal. -/
theorem not_isNormal_compl_cycleGraph_seven : ¬ IsNormal (cycleGraph 7)ᶜ := by
  rw [isNormal_compl_iff]
  exact not_isNormal_cycleGraph_seven

/-! ### Restricting star coverings on star-closed induced subgraphs -/

private lemma starCover_clique_subset_or_disjoint {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsStarCovering G 𝒞 𝒮) {D : StarDecomposition (starCoverGraph 𝒞)}
    (hD : D.edgeGraph = starCoverGraph 𝒞) {R : Set V} (hR : R ⊆ D.centers)
    {C : Set V} (hCm : C ∈ 𝒞) :
    C ⊆ (⋃ x ∈ R, D.starVerts x)ᶜ ∨ Disjoint C (⋃ x ∈ R, D.starVerts x)ᶜ := by
  let U : Set V := (⋃ x ∈ R, D.starVerts x)ᶜ
  rcases (isStarCovering_def G 𝒞 𝒮).mp h with ⟨_, hCard, _, _⟩
  rcases hCard C hCm with h1 | h2
  · rcases Set.ncard_eq_one.mp h1 with ⟨x, rfl⟩
    by_cases hxU : x ∈ U
    · exact Or.inl (Set.singleton_subset_iff.mpr hxU)
    · exact Or.inr (Set.disjoint_singleton_left.mpr hxU)
  · rcases Set.ncard_eq_two.mp h2 with ⟨a, b, hab, rfl⟩
    have hadj : D.edgeGraph.Adj a b := by rw [hD, starCoverGraph_adj]; exact ⟨hab, hCm⟩
    rw [StarDecomposition.edgeGraph_adj] at hadj
    have hsame : ∃ c ∈ D.centers, a ∈ D.starVerts c ∧ b ∈ D.starVerts c := by
      rcases hadj with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨a, ha, D.mem_centers_self_mem_starVerts a, D.leaves_subset_starVerts a hb⟩
      · exact ⟨b, hb, D.leaves_subset_starVerts b ha, D.mem_centers_self_mem_starVerts b⟩
    rcases hsame with ⟨c, hc, hac, hbc⟩
    by_cases hcR : c ∈ R
    · right
      rw [Set.disjoint_left]
      intro z hz hzU
      apply hzU
      refine Set.mem_iUnion₂.mpr ⟨c, hcR, ?_⟩
      rcases hz with rfl | hzb
      · exact hac
      · exact (Set.mem_singleton_iff.mp hzb) ▸ hbc
    · left
      intro z hz hzR
      rcases Set.mem_iUnion₂.mp hzR with ⟨r, hrR, hzr⟩
      have hcr : c = r := D.center_eq_of_mem_starVerts hc (hR hrR)
        (by rcases hz with rfl | hzb; exacts [hac, (Set.mem_singleton_iff.mp hzb) ▸ hbc]) hzr
      exact hcR (hcr ▸ hrR)

/-- Restricting a star covering `(𝒞, 𝒮)` and associated star decomposition `D` to the complement of
`⋃ x ∈ R, D.starVerts x` (for a subset `R ⊆ D.centers`) yields a star covering and star
decomposition of the induced subgraph `G.induce U` where `U = (⋃ x ∈ R, D.starVerts x)ᶜ`. -/
theorem IsStarCovering.induce_compl_biUnion_starVerts {G : SimpleGraph V} {𝒞 𝒮 : Set (Set V)}
    (h : IsStarCovering G 𝒞 𝒮) {D : StarDecomposition (starCoverGraph 𝒞)}
    (hD : D.edgeGraph = starCoverGraph 𝒞) {R : Set V} (hR : R ⊆ D.centers) :
    let U : Set V := (⋃ x ∈ R, D.starVerts x)ᶜ
    ∃ (𝒞' 𝒮' : Set (Set U)) (D' : StarDecomposition (starCoverGraph 𝒞')),
      IsStarCovering (G.induce U) 𝒞' 𝒮' ∧
        D'.edgeGraph = starCoverGraph 𝒞' ∧
        Subtype.val '' D'.centers = D.centers \ R ∧
        ∀ x : U, Subtype.val '' D'.leaves x = {w ∈ D.leaves x.1 | x.1 ∈ D.centers \ R} := by
  intro U
  rcases (isStarCovering_def G 𝒞 𝒮).mp h with ⟨hNC, hCard, hSing, _⟩
  rcases (isNormalCovering_def G 𝒞 𝒮).mp hNC with ⟨uC, uS, hcl, hind, hinter⟩
  by_cases hU : Nonempty U
  · have hC_dichot : ∀ C ∈ 𝒞, C ⊆ U ∨ Disjoint C U :=
      fun _ hCm ↦ starCover_clique_subset_or_disjoint h hD hR hCm
    let 𝒞' : Set (Set U) := {C' | (Subtype.val '' C') ∈ 𝒞}
    let 𝒮' : Set (Set U) := {S' | ∃ S ∈ 𝒮, S' = Subtype.val ⁻¹' S}
    let D' : StarDecomposition (starCoverGraph 𝒞') :=
      { centers := {x : U | x.1 ∈ D.centers \ R}
        leaves := fun x ↦ {y : U | y.1 ∈ D.leaves x.1 ∧ x.1 ∈ D.centers \ R}
        leaves_eq_empty_of_notMem := fun x hx ↦ by
          ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun h1 ↦ hx h1.2
        notMem_leaves_self := fun x hx ↦ D.notMem_leaves_self x.1 hx.1
        adj_of_mem_leaves := fun x y hx hy ↦ by
          have hpair : {x.1, y.1} ∈ 𝒞 := D.pair_mem_of_mem_leaves hD hx.1 hy.1
          rw [starCoverGraph_adj]
          refine ⟨fun hxy ↦ D.notMem_leaves_self x.1 (congrArg Subtype.val hxy ▸ hy.1), ?_⟩
          change (Subtype.val '' ({x, y} : Set U)) ∈ 𝒞
          simpa [Set.image_pair] using hpair
        pairwiseDisjoint_starVerts := fun x hx y hy hne ↦ by
          dsimp only [Function.onFun]
          rw [Set.disjoint_left]
          intro z hzx hzy
          have hzx' : z.1 ∈ D.starVerts x.1 := by
            rcases hzx with hzx_eq | h1
            · rw [hzx_eq]; exact D.mem_centers_self_mem_starVerts x.1
            · exact D.leaves_subset_starVerts x.1 h1.1
          have hzy' : z.1 ∈ D.starVerts y.1 := by
            rcases hzy with hzy_eq | h2
            · rw [hzy_eq]; exact D.mem_centers_self_mem_starVerts y.1
            · exact D.leaves_subset_starVerts y.1 h2.1
          exact hne (Subtype.ext (D.center_eq_of_mem_starVerts hx.1 hy.1 hzx' hzy'))
        biUnion_starVerts := by
          ext z
          simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
          rcases D.exists_unique_center_starVerts z.1 with ⟨c, hc, hzc⟩
          have hcR : c ∉ R := fun h' ↦ z.2 (Set.mem_iUnion₂.mpr ⟨c, h', hzc⟩)
          have hcU : c ∈ U := fun h' ↦ by
            rcases Set.mem_iUnion₂.mp h' with ⟨r, hrR, hcr⟩
            have := D.center_eq_of_mem_starVerts hc (hR hrR)
              (D.mem_centers_self_mem_starVerts c) hcr
            exact hcR (this ▸ hrR)
          refine ⟨⟨c, hcU⟩, ⟨hc, hcR⟩, ?_⟩
          rw [StarDecomposition.starVerts_def] at hzc
          rcases hzc with hzeq | hzl
          · left; exact Subtype.ext hzeq
          · right; exact ⟨hzl, hc, hcR⟩ }
    have hD'_edge : D'.edgeGraph = starCoverGraph 𝒞' := by
      ext u v
      simp only [StarDecomposition.edgeGraph_adj, D', starCoverGraph_adj, 𝒞', Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hu, hv⟩ | ⟨hv, hu⟩)
        · refine ⟨fun huv ↦ D.notMem_leaves_self u.1 (congrArg Subtype.val huv ▸ hv.1), ?_⟩
          simpa [Set.image_pair] using D.pair_mem_of_mem_leaves hD hu.1 hv.1
        · refine ⟨fun huv ↦ D.notMem_leaves_self v.1 (congrArg Subtype.val huv.symm ▸ hu.1), ?_⟩
          rw [Set.pair_comm]
          simpa [Set.image_pair] using D.pair_mem_of_mem_leaves hD hv.1 hu.1
      · rintro ⟨hne, hpair⟩
        have hadj : D.edgeGraph.Adj u.1 v.1 := by
          rw [hD, starCoverGraph_adj]
          exact ⟨Subtype.coe_ne_coe.mpr hne, by simpa [Set.image_pair] using hpair⟩
        rw [StarDecomposition.edgeGraph_adj] at hadj
        rcases hadj with ⟨huC, hvL⟩ | ⟨hvC, huL⟩
        · have huR : u.1 ∉ R := fun hr ↦
            u.2 (Set.mem_iUnion₂.mpr ⟨u.1, hr, D.mem_centers_self_mem_starVerts u.1⟩)
          exact Or.inl ⟨⟨huC, huR⟩, hvL, huC, huR⟩
        · have hvR : v.1 ∉ R := fun hr ↦
            v.2 (Set.mem_iUnion₂.mpr ⟨v.1, hr, D.mem_centers_self_mem_starVerts v.1⟩)
          exact Or.inr ⟨⟨hvC, hvR⟩, huL, hvC, hvR⟩
    have hNC' : IsNormalCovering (G.induce U) 𝒞' 𝒮' := by
      refine (isNormalCovering_def (G.induce U) 𝒞' 𝒮').mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · ext z
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true, 𝒞', Set.mem_ofPred_eq]
        rcases Set.mem_sUnion.mp (uC ▸ Set.mem_univ z.1) with ⟨C, hCm, hzC⟩
        rcases hC_dichot C hCm with hsub | hdisj
        · refine ⟨Subtype.val ⁻¹' C, ?_, hzC⟩
          rwa [Set.image_preimage_eq_iff.mpr (by simpa [Subtype.range_coe] using hsub)]
        · exact (Set.disjoint_left.mp hdisj hzC z.2).elim
      · ext z
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true, 𝒮', Set.mem_ofPred_eq]
        rcases Set.mem_sUnion.mp (uS ▸ Set.mem_univ z.1) with ⟨S, hSm, hzS⟩
        exact ⟨Subtype.val ⁻¹' S, ⟨S, hSm, rfl⟩, hzS⟩
      · intro C' hC'm a ha b hb hne
        exact hcl (Subtype.val '' C') hC'm ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (Subtype.coe_ne_coe.mpr hne)
      · rintro _ ⟨S, hSm, rfl⟩ a ha b hb hne hadj
        exact hind S hSm ha hb (Subtype.coe_ne_coe.mpr hne) hadj
      · rintro C' hC'm _ ⟨S, hSm, rfl⟩
        rcases hinter (Subtype.val '' C') hC'm S hSm with ⟨w, ⟨z, hzC', rfl⟩, hwS⟩
        exact ⟨z, hzC', hwS⟩
    refine ⟨𝒞', 𝒮', D', (isStarCovering_def (G.induce U) 𝒞' 𝒮').mpr ⟨hNC', ?_, ?_, D', hD'_edge⟩,
      hD'_edge, ?_, ?_⟩
    · intro C' hC'm
      have heq : (Subtype.val '' C').ncard = C'.ncard :=
        Set.ncard_image_of_injective C' Subtype.val_injective
      rw [← heq]
      exact hCard _ hC'm
    · intro x hx C' hC'm hC'2 hxC'
      have hx_sing : ({x.1} : Set V) ∈ 𝒞 := by simpa [𝒞'] using hx
      have hC'img2 : (Subtype.val '' C').ncard = 2 := by
        rwa [Set.ncard_image_of_injective C' Subtype.val_injective]
      exact hSing x.1 hx_sing (Subtype.val '' C') hC'm hC'img2 ⟨x, hxC', rfl⟩
    · ext w
      simp only [D', Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · rintro ⟨hwC, hwR⟩
        have hwU : w ∈ U := fun hr ↦ by
          rcases Set.mem_iUnion₂.mp hr with ⟨r, hrR, hwr⟩
          exact hwR (D.center_eq_of_mem_starVerts hwC (hR hrR)
            (D.mem_centers_self_mem_starVerts w) hwr ▸ hrR)
        exact ⟨⟨w, hwU⟩, ⟨hwC, hwR⟩, rfl⟩
    · intro x
      ext w
      simp only [D', Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · rintro ⟨hw, hxC, hxR⟩
        have hwU : w ∈ U := fun hr ↦ by
          rcases Set.mem_iUnion₂.mp hr with ⟨r, hrR, hwr⟩
          exact hxR (D.center_eq_of_mem_starVerts hxC (hR hrR)
            (D.leaves_subset_starVerts x.1 hw) hwr ▸ hrR)
        exact ⟨⟨w, hwU⟩, ⟨hw, hxC, hxR⟩, rfl⟩
  · have hEmptyU : IsEmpty U := not_nonempty_iff.mp hU
    have hdiff_empty : D.centers \ R = ∅ := by
      ext w
      simp only [Set.mem_sdiff, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hwC
      by_contra hwR
      have hwU : w ∈ U := fun hr ↦ by
        rcases Set.mem_iUnion₂.mp hr with ⟨r, hrR, hwr⟩
        exact hwR (D.center_eq_of_mem_starVerts hwC (hR hrR)
          (D.mem_centers_self_mem_starVerts w) hwr ▸ hrR)
      exact hEmptyU.false (⟨w, hwU⟩ : U)
    let D' : StarDecomposition (starCoverGraph (∅ : Set (Set U))) :=
      { centers := ∅
        leaves := fun _ ↦ ∅
        leaves_eq_empty_of_notMem := fun _ _ ↦ rfl
        notMem_leaves_self := fun _ ↦ Set.notMem_empty _
        adj_of_mem_leaves := fun x _ hx ↦ (Set.notMem_empty x hx).elim
        pairwiseDisjoint_starVerts := by simp
        biUnion_starVerts := by ext x; exact hEmptyU.elim x }
    have hD' : D'.edgeGraph = starCoverGraph ∅ := by ext x; exact hEmptyU.elim x
    have hNC' : IsNormalCovering (G.induce U) ∅ ∅ :=
      (isNormalCovering_def (G.induce U) ∅ ∅).mpr
        ⟨by ext x; exact hEmptyU.elim x, by ext x; exact hEmptyU.elim x,
          by simp, by simp, by simp⟩
    exact ⟨∅, ∅, D', (isStarCovering_def (G.induce U) ∅ ∅).mpr ⟨hNC', by simp, by simp, D', hD'⟩,
      hD', by simp [D', hdiff_empty], fun x ↦ hEmptyU.elim x⟩

/-! ### Private neighbors and private directed graphs over ordered blocks -/

/-- Given a simple graph `G`, an indexed tuple of blocks `Q : Fin k → Set V`, and `v ∈ Q i`, the
set of private neighbors of `v` in `G` over `Q` consists of vertices `w ∉ ⋃ j, Q j` adjacent to
`v` and to no other vertex in `⋃ j ≤ i, Q j`. -/
def privateNeighbors {k : ℕ} (G : SimpleGraph V) (Q : Fin k → Set V) (i : Fin k) (v : V) :
    Set V :=
  {w : V | w ∉ (⋃ j : Fin k, Q j) ∧ G.Adj v w ∧
    ∀ j : Fin k, j ≤ i → ∀ u ∈ Q j, G.Adj u w → u = v}

/-- Explicit membership criterion for `privateNeighbors G Q i v`. -/
theorem mem_privateNeighbors_iff {k : ℕ} {G : SimpleGraph V} {Q : Fin k → Set V}
    {i : Fin k} {v w : V} :
    w ∈ privateNeighbors G Q i v ↔
      w ∉ (⋃ j : Fin k, Q j) ∧ G.Adj v w ∧
        ∀ j : Fin k, j ≤ i → ∀ u ∈ Q j, G.Adj u w → u = v := by
  rfl

/-- Private-neighbor sets of distinct vertices `v₁ ∈ Q i₁` and `v₂ ∈ Q i₂` are disjoint. -/
theorem pairwiseDisjoint_privateNeighbors {k : ℕ} (G : SimpleGraph V) (Q : Fin k → Set V)
    {i₁ i₂ : Fin k} {v₁ v₂ : V} (hv₁ : v₁ ∈ Q i₁) (hv₂ : v₂ ∈ Q i₂) (hne : v₁ ≠ v₂) :
    Disjoint (privateNeighbors G Q i₁ v₁) (privateNeighbors G Q i₂ v₂) := by
  rw [Set.disjoint_left]
  intro w hw1 hw2
  rcases le_total i₁ i₂ with h12 | h21
  · exact hne (hw2.2.2 i₁ h12 v₁ hv₁ hw1.2.1)
  · exact hne (hw1.2.2 i₂ h21 v₂ hv₂ hw2.2.1).symm

/-- The private directed graph `Q*` on `V` (supported on `⋃ i, Q i`) over pairwise disjoint blocks
`Q : Fin k → Set V`, with an arc `u → v` when `u ∈ Q i` has a private neighbor `w` adjacent in `G`
to `v ∈ Q j` (`u ≠ v`). -/
def privateDigraph {k : ℕ} (G : SimpleGraph V) (Q : Fin k → Set V) : Digraph V where
  Adj u v := ∃ i j : Fin k, u ∈ Q i ∧ v ∈ Q j ∧ u ≠ v ∧
    ∃ w ∈ privateNeighbors G Q i u, G.Adj w v

/-- Unfolded adjacency relation of `privateDigraph G Q`. -/
theorem privateDigraph_adj {k : ℕ} {G : SimpleGraph V} {Q : Fin k → Set V} {u v : V} :
    (privateDigraph G Q).Adj u v ↔
      ∃ i j : Fin k, u ∈ Q i ∧ v ∈ Q j ∧ u ≠ v ∧
        ∃ w ∈ privateNeighbors G Q i u, G.Adj w v := by
  rfl

/-- Every arc of `privateDigraph G Q` strictly increases the block index (`i < j`). -/
theorem privateDigraph_lt_of_adj {k : ℕ} {G : SimpleGraph V} {Q : Fin k → Set V}
    (hQ : Pairwise (fun i j ↦ Disjoint (Q i) (Q j)))
    {i j : Fin k} {u v : V} (hu : u ∈ Q i) (hv : v ∈ Q j)
    (hadj : (privateDigraph G Q).Adj u v) : i < j := by
  rcases hadj with ⟨i', j', hu', hv', hne, w, hw, hwv⟩
  have hi : i' = i := by
    by_contra hne_i
    exact Set.disjoint_left.mp (hQ hne_i) hu' hu
  have hj : j' = j := by
    by_contra hne_j
    exact Set.disjoint_left.mp (hQ hne_j) hv' hv
  cases hi
  cases hj
  by_contra! hji
  exact hne (hw.2.2 j hji v hv hwv.symm).symm

/-- Out-section predicate on the private directed graph `privateDigraph G Q`: `X ⊆ ⋃ i, Q i` and
every `x ∈ X` is reachable from a single root `r ∈ ⋃ i, Q i` in `privateDigraph G Q`. -/
def IsPrivateOutSection {k : ℕ} (G : SimpleGraph V) (Q : Fin k → Set V) (X : Set V) : Prop :=
  X ⊆ (⋃ i : Fin k, Q i) ∧
    ∃ r ∈ (⋃ i : Fin k, Q i), ∀ x ∈ X, Relation.ReflTransGen (privateDigraph G Q).Adj r x

/-- Unfolded characterization of `IsPrivateOutSection G Q X`. -/
theorem isPrivateOutSection_def {k : ℕ} (G : SimpleGraph V) (Q : Fin k → Set V) (X : Set V) :
    IsPrivateOutSection G Q X ↔
      X ⊆ (⋃ i : Fin k, Q i) ∧
        ∃ r ∈ (⋃ i : Fin k, Q i), ∀ x ∈ X, Relation.ReflTransGen (privateDigraph G Q).Adj r x := by
  rfl

end StarDecomposition

end PaperLib.SimpleGraph
