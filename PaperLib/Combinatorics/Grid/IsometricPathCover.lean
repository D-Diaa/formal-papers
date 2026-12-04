module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal

/-!
# Isometric Path Covers, Grid Geodesics, and Square-Grid Cover Construction

This module develops isometric (geodesic) path covers and the isometric path number $\mathrm{ip}(G)$
of finite simple graphs, characterizes geodesics and coordinate-monotone walks on finite rectangular
grid graphs `Combinatorics.Grid.rectGridGraph`, and constructs the explicit $\lceil 2k / 3 \rceil$
isometric path cover of the square grid graph $\Gamma_{k, k}$ with disjointness properties.

## Main declarations

- `SimpleGraph.IsIsometricPathCover`, `SimpleGraph.isometricPathNum`,
  `SimpleGraph.exists_finset_card_eq_isometricPathNum`,
  `SimpleGraph.isometricPathNum_le_of_isIsometricPathCover`,
  `SimpleGraph.isometricPathNum_le_card_of_indexed`, `SimpleGraph.Iso.isometricPathNum_eq`:
  isometric path covers, minimum cover cardinality, finite realization, isomorphism invariance, and
  exact evaluations for `SimpleGraph.pathGraph` and `SimpleGraph.starGraph` on $\mathrm{Fin}\,4$.
- `Combinatorics.Grid.rectGridColRevIso`, `Combinatorics.Grid.isGeodesic_rectGridGraph_iff`,
  `Combinatorics.Grid.IsMonotonePPWalk`, `Combinatorics.Grid.IsMonotonePMWalk`,
  `Combinatorics.Grid.isMonotonePP_or_PM_of_isGeodesic`:
  column-reversal automorphism of `Combinatorics.Grid.rectGridGraph`, exact directional
  geodesic criterion, and classification of grid geodesics into $(+, +)$ and $(+, -)$ walks up
  to reversal.
- `Combinatorics.Grid.gridPWalk`, `Combinatorics.Grid.gridQWalk`,
  `Combinatorics.Grid.gridLWalk`, `Combinatorics.Grid.isometricPathNum_rectGridGraph_square_le`:
  explicit $(2k + 2) / 3 = \lceil 2k / 3 \rceil$ isometric path cover of
  `Combinatorics.Grid.rectGridGraph` $k$ $k$, together with pairwise vertex-disjointness of the
  $(+, +)$ and $(+, -)$ subfamilies and edge-disjointness between the two families.
-/

@[expose] public section

namespace SimpleGraph

section IsometricPathCover

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A family `ℱ` of walks in `G` (represented as elements of `Σ u v : V, G.Walk u v`) is an
**isometric path cover** of `G` if every walk in `ℱ` is a geodesic (shortest path) and every
vertex of `G` lies in the support of at least one walk in `ℱ`. -/
def IsIsometricPathCover (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ ℱ, p.2.2.IsGeodesic) ∧ ∀ w : V, ∃ p ∈ ℱ, w ∈ p.2.2.support

/-- Definitional expansion of `SimpleGraph.IsIsometricPathCover`. -/
lemma isIsometricPathCover_def (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) :
    G.IsIsometricPathCover ℱ ↔
      (∀ p ∈ ℱ, p.2.2.IsGeodesic) ∧ ∀ w : V, ∃ p ∈ ℱ, w ∈ p.2.2.support :=
  Iff.rfl

/-- Adding geodesic walks preserves the isometric path cover property. -/
lemma IsIsometricPathCover.mono {ℱ 𝒢 : Set (Σ u v : V, G.Walk u v)}
    (hℱ : G.IsIsometricPathCover ℱ) (hsub : ℱ ⊆ 𝒢) (hgeo : ∀ p ∈ 𝒢, p.2.2.IsGeodesic) :
    G.IsIsometricPathCover 𝒢 :=
  ⟨hgeo, fun w ↦ let ⟨p, hp, hw⟩ := hℱ.2 w; ⟨p, hsub hp, hw⟩⟩

/-- The set of all trivial single-vertex walks `Walk.nil` forms an isometric path cover of `G`. -/
lemma isIsometricPathCover_range_nil (G : SimpleGraph V) :
    G.IsIsometricPathCover (Set.range fun u : V ↦ ⟨u, u, Walk.nil⟩) := by
  refine ⟨?_, fun w ↦ ⟨⟨w, w, Walk.nil⟩, ⟨w, rfl⟩, by simp⟩⟩
  rintro p ⟨u, rfl⟩
  exact Walk.isGeodesic_nil

/-- On an empty vertex type, the empty family is an isometric path cover. -/
@[simp] lemma isIsometricPathCover_empty_iff :
    G.IsIsometricPathCover ∅ ↔ IsEmpty V := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun h ↦ ⟨fun _ hp ↦ (Set.notMem_empty _ hp).elim, ?_⟩⟩
  · obtain ⟨_, hp, -⟩ := h.2 v
    exact Set.notMem_empty _ hp
  · intro v
    exact (h.false v).elim

/-- The **isometric path number** $\mathrm{ip}(G)$ of a simple graph `G`, defined as the minimum
cardinality of a finite isometric path cover of `G`. -/
noncomputable def isometricPathNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
    ℱ.card = k ∧ G.IsIsometricPathCover (ℱ : Set _)}

/-- Definitional expansion of `SimpleGraph.isometricPathNum`. -/
lemma isometricPathNum_def (G : SimpleGraph V) :
    G.isometricPathNum =
      sInf {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
        ℱ.card = k ∧ G.IsIsometricPathCover (ℱ : Set _)} := rfl

/-- Any finite isometric path cover of `G` has cardinality at least `G.isometricPathNum`. -/
lemma isometricPathNum_le_of_isIsometricPathCover {ℱ : Finset (Σ u v : V, G.Walk u v)}
    (hℱ : G.IsIsometricPathCover (ℱ : Set _)) : G.isometricPathNum ≤ ℱ.card :=
  Nat.sInf_le ⟨ℱ, rfl, hℱ⟩

/-- An indexed family of geodesics covering all vertices of `G` bounds `G.isometricPathNum` by the
cardinality of the index type. -/
theorem isometricPathNum_le_card_of_indexed {ι : Type*} [Fintype ι]
    (f : ι → Σ u v : V, G.Walk u v) (hgeo : ∀ i, (f i).2.2.IsGeodesic)
    (hcov : ∀ w : V, ∃ i, w ∈ (f i).2.2.support) :
    G.isometricPathNum ≤ Fintype.card ι := by
  classical
  have himg : G.IsIsometricPathCover ((Finset.univ.image f : Finset _) : Set _) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨i, -, rfl⟩ := hp
      exact hgeo i
    · intro w
      obtain ⟨i, hi⟩ := hcov w
      exact ⟨f i, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i)), hi⟩
  exact (isometricPathNum_le_of_isIsometricPathCover himg).trans Finset.card_image_le |>.trans
    (by simp)

/-- On a finite graph, there exists a finite isometric path cover realizing
`G.isometricPathNum`. -/
theorem exists_finset_card_eq_isometricPathNum [Finite V] (G : SimpleGraph V) :
    ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = G.isometricPathNum ∧ G.IsIsometricPathCover (ℱ : Set _) := by
  classical
  let _ := Fintype.ofFinite V
  let ℱ₀ : Finset (Σ u v : V, G.Walk u v) := Finset.univ.image fun u : V ↦ ⟨u, u, Walk.nil⟩
  have hcov : G.IsIsometricPathCover (ℱ₀ : Set _) := by
    refine ⟨?_, fun w ↦ ⟨⟨w, w, Walk.nil⟩, ?_, by simp⟩⟩
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_image] at hp
      obtain ⟨u, -, rfl⟩ := hp
      exact Walk.isGeodesic_nil
    · exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have hne : {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = k ∧ G.IsIsometricPathCover (ℱ : Set _)}.Nonempty :=
    ⟨ℱ₀.card, ℱ₀, rfl, hcov⟩
  exact Nat.sInf_mem hne

/-- On a finite graph, `G.isometricPathNum` is at most the number of vertices. -/
theorem isometricPathNum_le_card [Fintype V] (G : SimpleGraph V) :
    G.isometricPathNum ≤ Fintype.card V :=
  isometricPathNum_le_card_of_indexed (fun u : V ↦ ⟨u, u, Walk.nil⟩)
    (fun _ ↦ Walk.isGeodesic_nil) (fun w ↦ ⟨w, by simp⟩)

/-- Every finite nonempty simple graph has isometric path number at least `1`. -/
theorem one_le_isometricPathNum [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.isometricPathNum := by
  obtain ⟨ℱ, hcard, hcov⟩ := G.exists_finset_card_eq_isometricPathNum
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨p, hp, -⟩ := hcov.2 v
  have hpos : 0 < ℱ.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- Every graph on an empty vertex type has isometric path number `0`. -/
@[simp] theorem isometricPathNum_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.isometricPathNum = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  have hcov : G.IsIsometricPathCover ((∅ : Finset (Σ u v : V, G.Walk u v)) : Set _) := by
    rw [Finset.coe_empty, isIsometricPathCover_empty_iff]
    exact ‹IsEmpty V›
  simpa using isometricPathNum_le_of_isIsometricPathCover hcov

private def walkSigmaIsoMap (e : G ≃g H) :
    (Σ u v : V, G.Walk u v) ↪ (Σ x y : W, H.Walk x y) where
  toFun p := ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩
  inj' := by
    rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ heq
    have hu : u₁ = u₂ := e.injective (congrArg Sigma.fst heq)
    subst hu
    have h2 :
        (⟨e v₁, p₁.map e.toHom⟩ : Σ y : W, H.Walk (e u₁) y) =
          ⟨e v₂, p₂.map e.toHom⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hv : v₁ = v₂ := e.injective (congrArg Sigma.fst h2)
    subst hv
    have hp : p₁.map e.toHom = p₂.map e.toHom := eq_of_heq (Sigma.ext_iff.mp h2).2
    have hpeq := Walk.map_injective_of_injective (f := e.toHom) e.injective u₁ v₁ hp
    subst hpeq
    rfl

private lemma isIsometricPathCover_finset_map (e : G ≃g H)
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsIsometricPathCover (ℱ : Set _)) :
    H.IsIsometricPathCover ((ℱ.map (walkSigmaIsoMap e) : Finset _) : Set _) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [Finset.mem_coe, Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact (hℱ.1 p hp).map_iso e
  · intro w
    obtain ⟨p, hp, hmem⟩ := hℱ.2 (e.symm w)
    refine ⟨walkSigmaIsoMap e p, Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hp), ?_⟩
    change w ∈ (p.2.2.map e.toHom).support
    rw [Walk.support_map, List.mem_map]
    exact ⟨e.symm w, hmem, by simp⟩

/-- Graph isomorphisms preserve the isometric path number. -/
theorem Iso.isometricPathNum_eq (e : G ≃g H) :
    G.isometricPathNum = H.isometricPathNum := by
  have heq :
      {k : ℕ | ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
        ℱ.card = k ∧ G.IsIsometricPathCover (ℱ : Set _)} =
      {k : ℕ | ∃ 𝒢 : Finset (Σ x y : W, H.Walk x y),
        𝒢.card = k ∧ H.IsIsometricPathCover (𝒢 : Set _)} := by
    ext k
    constructor
    · rintro ⟨ℱ, rfl, hℱ⟩
      exact ⟨ℱ.map (walkSigmaIsoMap e), Finset.card_map _, isIsometricPathCover_finset_map e hℱ⟩
    · rintro ⟨𝒢, rfl, h𝒢⟩
      exact ⟨𝒢.map (walkSigmaIsoMap e.symm), Finset.card_map _,
        isIsometricPathCover_finset_map e.symm h𝒢⟩
  simp only [isometricPathNum, heq]

section CanonicalWitnesses

/-- Explicit walk from `0` to `n` along `SimpleGraph.pathGraph (n + 1)`. -/
def pathGraphSpanWalk (n : ℕ) :
    (pathGraph (n + 1)).Walk (0 : Fin (n + 1)) (Fin.last n) :=
  walkOfStepSeq (fun r : Fin (n + 1) ↦ r) fun r ↦ by simp [pathGraph_adj]

/-- `SimpleGraph.pathGraphSpanWalk` has length `n`. -/
@[simp] lemma length_pathGraphSpanWalk (n : ℕ) :
    (pathGraphSpanWalk n).length = n :=
  length_walkOfStepSeq _ _

/-- Every vertex of `Fin (n + 1)` belongs to the support of `SimpleGraph.pathGraphSpanWalk n`. -/
lemma mem_support_pathGraphSpanWalk (n : ℕ) (w : Fin (n + 1)) :
    w ∈ (pathGraphSpanWalk n).support := by
  rw [Walk.mem_support_iff_exists_getVert]
  refine ⟨w.val, ?_, by rw [length_pathGraphSpanWalk]; exact Nat.le_of_lt_succ w.isLt⟩
  rw [pathGraphSpanWalk, getVert_walkOfStepSeq _ _ w.val (Nat.le_of_lt_succ w.isLt)]

/-- `SimpleGraph.pathGraphSpanWalk n` is a geodesic in `SimpleGraph.pathGraph (n + 1)`. -/
theorem isGeodesic_pathGraphSpanWalk (n : ℕ) :
    (pathGraphSpanWalk n).IsGeodesic := by
  rw [Walk.isGeodesic_iff]
  refine le_antisymm ?_ (SimpleGraph.dist_le _)
  have hd : n ≤ (pathGraph (n + 1)).dist (0 : Fin (n + 1)) (Fin.last n) := by
    obtain ⟨p, hp⟩ := ((connected_pathGraph_add_one n) 0 (Fin.last n)).exists_walk_length_eq_dist
    have hmem : ∀ i : Fin (n + 1), i ∈ p.support := fun i ↦
      Walk.mem_support_hasse_of_ge_of_le (α := Fin (n + 1)) p (Fin.zero_le i) (Fin.le_last i)
    have hsub : (Finset.univ : Finset (Fin (n + 1))) ⊆ p.support.toFinset :=
      fun i _ ↦ List.mem_toFinset.mpr (hmem i)
    have hcard : n + 1 ≤ p.support.length := by
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hc
      exact hc.trans (List.toFinset_card_le p.support)
    have hlen := p.length_support
    omega
  rw [length_pathGraphSpanWalk]
  exact hd

/-- Every nonempty path graph `SimpleGraph.pathGraph (n + 1)` has isometric path number `1`. -/
theorem isometricPathNum_pathGraph (n : ℕ) :
    (pathGraph (n + 1)).isometricPathNum = 1 := by
  refine le_antisymm ?_ (one_le_isometricPathNum _)
  have h1 := isometricPathNum_le_card_of_indexed
    (G := pathGraph (n + 1)) (ι := Unit)
    (fun _ ↦ ⟨0, Fin.last n, pathGraphSpanWalk n⟩)
    (fun _ ↦ isGeodesic_pathGraphSpanWalk n)
    (fun w ↦ ⟨(), mem_support_pathGraphSpanWalk n w⟩)
  simpa using h1

/-- In any finite star graph `starGraph r`, at least `Fintype.card V / 2` geodesics are needed
in any isometric path cover, giving a nontrivial lower bound when `4 ≤ Fintype.card V`. -/
theorem div_two_le_isometricPathNum_starGraph {V : Type*} [Fintype V] (r : V) :
    Fintype.card V / 2 ≤ (starGraph r).isometricPathNum := by
  classical
  obtain ⟨ℱ, hcard, hcov⟩ := (starGraph r).exists_finset_card_eq_isometricPathNum
  rw [← hcard]
  have hle : ∀ p ∈ ℱ, p.2.2.length ≤ 2 := by
    rintro ⟨u, v, w⟩ hp
    have hgeo := hcov.1 ⟨u, v, w⟩ hp
    change w.IsGeodesic at hgeo
    rw [Walk.isGeodesic_iff.mp hgeo]
    by_cases heq : u = v
    · subst heq; simp
    · by_cases h1 : u = r
      · subst h1
        have hadj : (starGraph u).Adj u v := starGraph_center_adj heq
        exact (dist_eq_one_iff_adj.mpr hadj).le.trans (by omega)
      · by_cases h2 : v = r
        · subst h2
          have hadj : (starGraph v).Adj u v := starGraph_center_adj' (Ne.symm h1)
          exact (dist_eq_one_iff_adj.mpr hadj).le.trans (by omega)
        · have h1r : (starGraph r).Adj u r := starGraph_center_adj' (Ne.symm h1)
          have hr2 : (starGraph r).Adj r v := starGraph_center_adj (Ne.symm h2)
          exact SimpleGraph.dist_le (.cons h1r (.cons hr2 .nil))
  have hleaf : ∀ p ∈ ℱ, (p.2.2.support.toFinset.erase r).card ≤ 2 := by
    rintro ⟨u, v, w⟩ hp
    dsimp only
    have hp_len := hle ⟨u, v, w⟩ hp
    change w.length ≤ 2 at hp_len
    by_cases hr : r ∈ w.support
    · have hcard_supp : w.support.toFinset.card ≤ 3 :=
        (List.toFinset_card_le _).trans (by rw [w.length_support]; omega)
      have hmem : r ∈ w.support.toFinset := List.mem_toFinset.mpr hr
      have hc := Finset.card_erase_add_one hmem
      omega
    · have h0 : w.length = 0 := by
        cases w with
        | nil => rfl
        | cons hadj w' =>
          exfalso
          apply hr
          rw [Walk.support_cons, List.mem_cons]
          rcases (starGraph_adj.mp hadj).2 with h1 | h2
          · exact Or.inl h1.symm
          · exact Or.inr (h2 ▸ Walk.start_mem_support w')
      have hcard_supp : w.support.toFinset.card ≤ 1 :=
        (List.toFinset_card_le _).trans (by rw [w.length_support, h0])
      exact (Finset.card_erase_le).trans hcard_supp |>.trans (by omega)
  have huni : (Finset.univ.erase r : Finset V) ⊆
      ℱ.biUnion fun p ↦ p.2.2.support.toFinset.erase r := by
    intro v hv
    rw [Finset.mem_erase] at hv
    obtain ⟨p, hp, hmem⟩ := hcov.2 v
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_erase.mpr ⟨hv.1, List.mem_toFinset.mpr hmem⟩⟩
  have hsum : Fintype.card V - 1 ≤ 2 * ℱ.card := by
    have hc1 := Finset.card_le_card huni
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hc1
    have hc2 := Finset.card_biUnion_le (s := ℱ) (t := fun p ↦ p.2.2.support.toFinset.erase r)
    have hc3 : ∑ p ∈ ℱ, (p.2.2.support.toFinset.erase r).card ≤ ∑ _p ∈ ℱ, 2 :=
      Finset.sum_le_sum fun p hp ↦ hleaf p hp
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hc3
    omega
  omega

/-- **Nontrivial witness (`ip = 2`)**: the four-vertex star graph `starGraph (0 : Fin 4)` has
isometric path number exactly `2`. -/
theorem isometricPathNum_starGraph_four :
    (starGraph (0 : Fin 4)).isometricPathNum = 2 := by
  refine le_antisymm ?_ (by simpa using div_two_le_isometricPathNum_starGraph (0 : Fin 4))
  have h10 : (starGraph (0 : Fin 4)).Adj 1 0 := starGraph_center_adj' (by decide)
  have h02 : (starGraph (0 : Fin 4)).Adj 0 2 := starGraph_center_adj (by decide)
  have h03 : (starGraph (0 : Fin 4)).Adj 0 3 := starGraph_center_adj (by decide)
  let w₁ : (starGraph (0 : Fin 4)).Walk 1 2 := .cons h10 (.cons h02 .nil)
  let w₂ : (starGraph (0 : Fin 4)).Walk 0 3 := .cons h03 .nil
  have hw₁ : w₁.IsGeodesic := by
    rw [Walk.isGeodesic_iff]
    refine le_antisymm ?_ (SimpleGraph.dist_le _)
    by_contra! hlt
    have hw1len : w₁.length = 2 := rfl
    rw [hw1len] at hlt
    have hpos : 0 < (starGraph (0 : Fin 4)).dist 1 2 :=
      ((connected_starGraph (0 : Fin 4)) 1 2).pos_dist_of_ne (by decide)
    have h1 : (starGraph (0 : Fin 4)).dist 1 2 = 1 := by omega
    have hadj : (starGraph (0 : Fin 4)).Adj 1 2 := dist_eq_one_iff_adj.mp h1
    simp [starGraph_adj] at hadj
  have hw₂ : w₂.IsGeodesic := Walk.isGeodesic_cons_nil h03
  let f : Fin 2 → Σ u v : Fin 4, (starGraph (0 : Fin 4)).Walk u v :=
    fun i ↦ if i = 0 then ⟨1, 2, w₁⟩ else ⟨0, 3, w₂⟩
  have hcov : ∀ w : Fin 4, ∃ i, w ∈ (f i).2.2.support := by
    intro w
    fin_cases w
    · exact ⟨0, by simp [f, w₁]⟩
    · exact ⟨0, by simp [f, w₁]⟩
    · exact ⟨0, by simp [f, w₁]⟩
    · exact ⟨1, by simp [f, w₂]⟩
  have hgeo : ∀ i : Fin 2, (f i).2.2.IsGeodesic := by
    intro i
    fin_cases i
    · simpa [f] using hw₁
    · simpa [f] using hw₂
  simpa using isometricPathNum_le_card_of_indexed f hgeo hcov

end CanonicalWitnesses

end IsometricPathCover

end SimpleGraph

namespace Combinatorics.Grid

section GridGeodesicAndMonotonicity

/-- Column-reversal automorphism $(r, c) \mapsto (r, \mathrm{Fin.rev}\,c)$ of
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
def rectGridColRevIso (m n : ℕ) : rectGridGraph m n ≃g rectGridGraph m n where
  toEquiv := Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm
  map_rel_iff' {u v} := by
    rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Fin.revPerm_apply,
      rectGridGraph_adj, rectGridDist_def]
    have h1 : ((Fin.rev u₂ : ℕ) : ℤ) = (n : ℤ) - 1 - u₂ := by simp [Fin.val_rev]; omega
    have h2 : ((Fin.rev v₂ : ℕ) : ℤ) = (n : ℤ) - 1 - v₂ := by simp [Fin.val_rev]; omega
    rw [h1, h2]
    omega

/-- The underlying equivalence of `Combinatorics.Grid.rectGridColRevIso`. -/
lemma rectGridColRevIso_def (m n : ℕ) :
    (rectGridColRevIso m n).toEquiv = Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm := rfl

/-- Evaluation of `Combinatorics.Grid.rectGridColRevIso`. -/
@[simp, grind =] lemma rectGridColRevIso_apply {m n : ℕ} (u : Fin m × Fin n) :
    rectGridColRevIso m n u = (u.1, Fin.rev u.2) := rfl

/-- Inverse evaluation of `Combinatorics.Grid.rectGridColRevIso`. -/
@[grind =] lemma rectGridColRevIso_symm_apply {m n : ℕ} (u : Fin m × Fin n) :
    (rectGridColRevIso m n).symm u = (u.1, Fin.rev u.2) := by
  rw [(rectGridColRevIso m n).symm_apply_eq]
  ext <;> simp

/-- `Combinatorics.Grid.rectGridColRevIso` is an involution. -/
@[simp] lemma rectGridColRevIso_symm (m n : ℕ) :
    (rectGridColRevIso m n).symm = rectGridColRevIso m n := by
  ext u <;> simp [rectGridColRevIso_symm_apply]

private lemma isUpStep_colRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsUpStep (rectGridColRevIso m n u) (rectGridColRevIso m n v) ↔ IsUpStep u v := by
  simp [isUpStep_iff, Fin.rev_inj]

private lemma isDownStep_colRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsDownStep (rectGridColRevIso m n u) (rectGridColRevIso m n v) ↔ IsDownStep u v := by
  simp [isDownStep_iff, Fin.rev_inj]

private lemma isLeftStep_colRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsLeftStep (rectGridColRevIso m n u) (rectGridColRevIso m n v) ↔ IsRightStep u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  simp only [rectGridColRevIso_apply, isLeftStep_iff, isRightStep_iff, Fin.val_rev]
  omega

private lemma isRightStep_colRev_iff {m n : ℕ} {u v : Fin m × Fin n} :
    IsRightStep (rectGridColRevIso m n u) (rectGridColRevIso m n v) ↔ IsLeftStep u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  simp only [rectGridColRevIso_apply, isRightStep_iff, isLeftStep_iff, Fin.val_rev]
  omega

private lemma stepCount_map_colRev_aux {m n : ℕ} (P Q : Fin m × Fin n → Fin m × Fin n → Prop)
    [DecidableRel P] [DecidableRel Q]
    (hPQ : ∀ x y, P (rectGridColRevIso m n x) (rectGridColRevIso m n y) ↔ Q x y)
    {u v : Fin m × Fin n} (w : (rectGridGraph m n).Walk u v) :
    (w.map (rectGridColRevIso m n).toHom).darts.countP (fun d ↦ decide (P d.fst d.snd)) =
      w.darts.countP (fun d ↦ decide (Q d.fst d.snd)) := by
  induction w with
  | nil => simp
  | @cons x y z h p ih =>
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.darts_cons, SimpleGraph.Walk.darts_cons,
      List.countP_cons, List.countP_cons, ih]
    have hxy := hPQ x y
    simp only [rectGridColRevIso_apply] at hxy
    by_cases hq : Q x y <;> simp [hq, hxy]

/-- Column reversal preserves `Combinatorics.Grid.upStepCount`. -/
@[simp, grind =] lemma upStepCount_map_colRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    upStepCount (w.map (rectGridColRevIso m n).toHom) = upStepCount w :=
  stepCount_map_colRev_aux IsUpStep IsUpStep (fun _ _ ↦ isUpStep_colRev_iff) w

/-- Column reversal preserves `Combinatorics.Grid.downStepCount`. -/
@[simp, grind =] lemma downStepCount_map_colRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    downStepCount (w.map (rectGridColRevIso m n).toHom) = downStepCount w :=
  stepCount_map_colRev_aux IsDownStep IsDownStep (fun _ _ ↦ isDownStep_colRev_iff) w

/-- Column reversal maps rightward steps to leftward steps. -/
@[simp, grind =] lemma leftStepCount_map_colRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    leftStepCount (w.map (rectGridColRevIso m n).toHom) = rightStepCount w :=
  stepCount_map_colRev_aux IsLeftStep IsRightStep (fun _ _ ↦ isLeftStep_colRev_iff) w

/-- Column reversal maps leftward steps to rightward steps. -/
@[simp, grind =] lemma rightStepCount_map_colRev {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    rightStepCount (w.map (rectGridColRevIso m n).toHom) = leftStepCount w :=
  stepCount_map_colRev_aux IsRightStep IsLeftStep (fun _ _ ↦ isRightStep_colRev_iff) w

/-- **Exact Geodesic Criterion on Rectangular Grids**: a walk $w$ in
`Combinatorics.Grid.rectGridGraph` is a geodesic if and only if it takes no opposing vertical
steps (not both up and down) and no opposing horizontal steps (not both left and right). -/
theorem isGeodesic_rectGridGraph_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    w.IsGeodesic ↔
      (upStepCount w = 0 ∨ downStepCount w = 0) ∧
        (leftStepCount w = 0 ∨ rightStepCount w = 0) := by
  rw [SimpleGraph.Walk.isGeodesic_iff, rectGridGraph_dist, rectGridDist_def,
    walk_length_eq_stepCounts]
  have hv := intCast_fst_sub_eq_down_sub_up w
  have hh := intCast_snd_sub_eq_right_sub_left w
  omega

/-- Predicate for a $(+, +)$-monotone grid walk (row nondecreasing, column nondecreasing): no
upward steps and no leftward steps. -/
def IsMonotonePPWalk {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) : Prop :=
  upStepCount w = 0 ∧ leftStepCount w = 0

/-- Predicate for a $(+, -)$-monotone grid walk (row nonincreasing, column nondecreasing): no
downward steps and no leftward steps. -/
def IsMonotonePMWalk {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) : Prop :=
  downStepCount w = 0 ∧ leftStepCount w = 0

/-- Coordinate step-count unfolding of `Combinatorics.Grid.IsMonotonePPWalk`. -/
@[simp, grind =] lemma isMonotonePPWalk_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePPWalk w ↔ upStepCount w = 0 ∧ leftStepCount w = 0 := Iff.rfl

/-- Coordinate step-count unfolding of `Combinatorics.Grid.IsMonotonePMWalk`. -/
@[simp, grind =] lemma isMonotonePMWalk_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePMWalk w ↔ downStepCount w = 0 ∧ leftStepCount w = 0 := Iff.rfl

/-- Every $(+, +)$-monotone walk in `Combinatorics.Grid.rectGridGraph` is a geodesic. -/
lemma IsMonotonePPWalk.isGeodesic {m n : ℕ} {u v : Fin m × Fin n}
    {w : (rectGridGraph m n).Walk u v} (hw : IsMonotonePPWalk w) : w.IsGeodesic :=
  (isGeodesic_rectGridGraph_iff w).mpr ⟨Or.inl hw.1, Or.inl hw.2⟩

/-- Every $(+, -)$-monotone walk in `Combinatorics.Grid.rectGridGraph` is a geodesic. -/
lemma IsMonotonePMWalk.isGeodesic {m n : ℕ} {u v : Fin m × Fin n}
    {w : (rectGridGraph m n).Walk u v} (hw : IsMonotonePMWalk w) : w.IsGeodesic :=
  (isGeodesic_rectGridGraph_iff w).mpr ⟨Or.inr hw.1, Or.inl hw.2⟩

/-- Reversing a column-reversed $(+, +)$-monotone walk yields a $(+, -)$-monotone walk. -/
lemma isMonotonePMWalk_reverse_map_colRev_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePMWalk (w.map (rectGridColRevIso m n).toHom).reverse ↔ IsMonotonePPWalk w := by
  rw [isMonotonePMWalk_iff, isMonotonePPWalk_iff, downStepCount_reverse, leftStepCount_reverse,
    upStepCount_map_colRev, rightStepCount_map_colRev]

/-- Reversing a column-reversed $(+, -)$-monotone walk yields a $(+, +)$-monotone walk. -/
lemma isMonotonePPWalk_reverse_map_colRev_iff {m n : ℕ} {u v : Fin m × Fin n}
    (w : (rectGridGraph m n).Walk u v) :
    IsMonotonePPWalk (w.map (rectGridColRevIso m n).toHom).reverse ↔ IsMonotonePMWalk w := by
  rw [isMonotonePPWalk_iff, isMonotonePMWalk_iff, upStepCount_reverse, leftStepCount_reverse,
    downStepCount_map_colRev, rightStepCount_map_colRev]

/-- Every geodesic walk in `Combinatorics.Grid.rectGridGraph` is either $(+, +)$-monotone or
$(+, -)$-monotone up to walk reversal. -/
theorem isMonotonePP_or_PM_of_isGeodesic {m n : ℕ} {u v : Fin m × Fin n}
    {w : (rectGridGraph m n).Walk u v} (hw : w.IsGeodesic) :
    IsMonotonePPWalk w ∨ IsMonotonePPWalk w.reverse ∨
      IsMonotonePMWalk w ∨ IsMonotonePMWalk w.reverse := by
  obtain ⟨hvert, hhoriz⟩ := (isGeodesic_rectGridGraph_iff w).mp hw
  rcases hvert with hu | hd <;> rcases hhoriz with hl | hr
  · exact Or.inl ⟨hu, hl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨by simp [hu], by simp [hr]⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hd, hl⟩))
  · exact Or.inr (Or.inl ⟨by simp [hd], by simp [hr]⟩)

/-- Concatenation preserves `Combinatorics.Grid.IsMonotonePPWalk`. -/
lemma IsMonotonePPWalk.append {m n : ℕ} {u v w : Fin m × Fin n}
    {p : (rectGridGraph m n).Walk u v} {q : (rectGridGraph m n).Walk v w}
    (hp : IsMonotonePPWalk p) (hq : IsMonotonePPWalk q) : IsMonotonePPWalk (p.append q) := by
  simp [isMonotonePPWalk_iff, hp.1, hp.2, hq.1, hq.2]

/-- Concatenation preserves `Combinatorics.Grid.IsMonotonePMWalk`. -/
lemma IsMonotonePMWalk.append {m n : ℕ} {u v w : Fin m × Fin n}
    {p : (rectGridGraph m n).Walk u v} {q : (rectGridGraph m n).Walk v w}
    (hp : IsMonotonePMWalk p) (hq : IsMonotonePMWalk q) : IsMonotonePMWalk (p.append q) := by
  simp [isMonotonePMWalk_iff, hp.1, hp.2, hq.1, hq.2]

end GridGeodesicAndMonotonicity

section AxisAlignedWalks

/-- Auxiliary horizontal rightward grid walk of `d` steps starting at `(r, c)`. -/
def horizRightWalkFrom {m n : ℕ} (r : Fin m) :
    ∀ (c d : ℕ) (hcd : c + d < n),
      (rectGridGraph m n).Walk (r, ⟨c, by omega⟩) (r, ⟨c + d, hcd⟩)
  | _, 0, _ => .nil
  | c, d + 1, hcd =>
    have hadj : (rectGridGraph m n).Adj (r, ⟨c, by omega⟩) (r, ⟨c + 1, by omega⟩) :=
      IsRightStep.adj ⟨rfl, rfl⟩
    (SimpleGraph.Walk.cons hadj
      (horizRightWalkFrom r (c + 1) d (Nat.add_right_comm c 1 d ▸ hcd))).copy
      rfl (Prod.ext rfl (Fin.ext (Nat.add_right_comm c 1 d)))

private lemma mem_support_horizRightWalkFrom {m n : ℕ} (r : Fin m) :
    ∀ (c d : ℕ) (hcd : c + d < n) (u : Fin m × Fin n),
      u ∈ (horizRightWalkFrom r c d hcd).support ↔ u.1 = r ∧ c ≤ (u.2 : ℕ) ∧ (u.2 : ℕ) ≤ c + d
  | c, 0, hcd, u => by
    simp only [horizRightWalkFrom, SimpleGraph.Walk.support_nil, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl; exact ⟨rfl, le_rfl, le_rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact Prod.ext h1 (Fin.ext (by dsimp only; omega))
  | c, d + 1, hcd, u => by
    rw [horizRightWalkFrom, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_cons,
      List.mem_cons]
    have ih := mem_support_horizRightWalkFrom r (c + 1) d (Nat.add_right_comm c 1 d ▸ hcd) u
    rw [ih]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨rfl, le_rfl, by dsimp only; omega⟩
      · exact ⟨h1, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.eq_or_lt_of_le h2 with hc | hlt
      · exact Or.inl (Prod.ext h1 (Fin.ext hc.symm))
      · exact Or.inr ⟨h1, by omega, by omega⟩

private lemma edges_horizRightWalkFrom {m n : ℕ} (r : Fin m) :
    ∀ (c d : ℕ) (hcd : c + d < n) (a b : Fin m × Fin n),
      s(a, b) ∈ (horizRightWalkFrom r c d hcd).edges →
        a.1 = r ∧ b.1 = r ∧ ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2)
  | _, 0, _, _, _, he => by simp [horizRightWalkFrom] at he
  | c, d + 1, hcd, a, b, he => by
    rw [horizRightWalkFrom, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_cons,
      List.mem_cons] at he
    rcases he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl, Or.inl rfl⟩
      · exact ⟨rfl, rfl, Or.inr rfl⟩
    · exact edges_horizRightWalkFrom r (c + 1) d (Nat.add_right_comm c 1 d ▸ hcd) a b he

private lemma stepCounts_horizRightWalkFrom {m n : ℕ} (r : Fin m) :
    ∀ (c d : ℕ) (hcd : c + d < n),
      upStepCount (horizRightWalkFrom r c d hcd) = 0 ∧
        downStepCount (horizRightWalkFrom r c d hcd) = 0 ∧
        leftStepCount (horizRightWalkFrom r c d hcd) = 0
  | _, 0, _ => by simp [horizRightWalkFrom]
  | c, d + 1, hcd => by
    have ih := stepCounts_horizRightWalkFrom r (c + 1) d (Nat.add_right_comm c 1 d ▸ hcd)
    simp [horizRightWalkFrom, ih]
    omega

/-- Horizontal rightward grid walk from `(r, c₁)` to `(r, c₂)` when `c₁ ≤ c₂`. -/
def horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂) :
    (rectGridGraph m n).Walk (r, c₁) (r, c₂) :=
  (horizRightWalkFrom r c₁.val (c₂.val - c₁.val)
    (by have := c₂.isLt; have := Fin.le_def.mp hc; omega)).copy
    rfl (Prod.ext rfl (Fin.ext (Nat.add_sub_of_le (Fin.le_def.mp hc))))

/-- Membership in the support of `Combinatorics.Grid.horizRightWalk`. -/
lemma mem_support_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂)
    (u : Fin m × Fin n) :
    u ∈ (horizRightWalk r hc).support ↔ u.1 = r ∧ c₁ ≤ u.2 ∧ u.2 ≤ c₂ := by
  rw [horizRightWalk, SimpleGraph.Walk.support_copy, mem_support_horizRightWalkFrom]
  have := Fin.le_def.mp hc
  simp only [Fin.le_def]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, by omega⟩

/-- Edge characterization for `Combinatorics.Grid.horizRightWalk`. -/
lemma edges_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂)
    {a b : Fin m × Fin n} (he : s(a, b) ∈ (horizRightWalk r hc).edges) :
    a.1 = r ∧ b.1 = r ∧ ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2) := by
  rw [horizRightWalk, SimpleGraph.Walk.edges_copy] at he
  exact edges_horizRightWalkFrom r c₁.val (c₂.val - c₁.val)
    (by have := c₂.isLt; have := Fin.le_def.mp hc; omega) a b he

/-- `Combinatorics.Grid.horizRightWalk` has zero upward, downward, and leftward steps. -/
lemma stepCounts_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂) :
    upStepCount (horizRightWalk r hc) = 0 ∧
      downStepCount (horizRightWalk r hc) = 0 ∧
      leftStepCount (horizRightWalk r hc) = 0 := by
  simp [horizRightWalk, stepCounts_horizRightWalkFrom]

/-- `Combinatorics.Grid.horizRightWalk` has zero upward steps. -/
@[simp] lemma upStepCount_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂) :
    upStepCount (horizRightWalk r hc) = 0 := (stepCounts_horizRightWalk r hc).1

/-- `Combinatorics.Grid.horizRightWalk` has zero downward steps. -/
@[simp] lemma downStepCount_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂) :
    downStepCount (horizRightWalk r hc) = 0 := (stepCounts_horizRightWalk r hc).2.1

/-- `Combinatorics.Grid.horizRightWalk` has zero leftward steps. -/
@[simp] lemma leftStepCount_horizRightWalk {m n : ℕ} (r : Fin m) {c₁ c₂ : Fin n} (hc : c₁ ≤ c₂) :
    leftStepCount (horizRightWalk r hc) = 0 := (stepCounts_horizRightWalk r hc).2.2

/-- Vertical downward grid walk from `(r₁, c)` to `(r₂, c)` when `r₁ ≤ r₂`. -/
def vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    (rectGridGraph m n).Walk (r₁, c) (r₂, c) :=
  ((horizRightWalk c hr).map (rectGridSwapIso n m).toHom).copy
    (rectGridSwapIso_apply (c, r₁)) (rectGridSwapIso_apply (c, r₂))

/-- Membership in the support of `Combinatorics.Grid.vertDownWalk`. -/
lemma mem_support_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂)
    (u : Fin m × Fin n) :
    u ∈ (vertDownWalk c hr).support ↔ u.2 = c ∧ r₁ ≤ u.1 ∧ u.1 ≤ r₂ := by
  rw [vertDownWalk, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_support_horizRightWalk] at hw
    simpa [Prod.swap] using hw
  · intro hu
    refine ⟨u.swap, ?_, by simp⟩
    rw [mem_support_horizRightWalk]
    exact hu

/-- Edge characterization for `Combinatorics.Grid.vertDownWalk`. -/
lemma edges_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂)
    {a b : Fin m × Fin n} (he : s(a, b) ∈ (vertDownWalk c hr).edges) :
    a.2 = c ∧ b.2 = c ∧ ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1) := by
  rw [vertDownWalk, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map, List.mem_map] at he
  obtain ⟨e', he', hee⟩ := he
  rcases e' with ⟨a', b'⟩
  have hswap : s(a, b) = s(a'.swap, b'.swap) := hee.symm
  rw [Sym2.eq_iff] at hswap
  have h1 := edges_horizRightWalk c hr he'
  rcases hswap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa [Prod.swap, eq_comm] using h1
  · exact ⟨h1.2.1, h1.1, h1.2.2.symm⟩

/-- `Combinatorics.Grid.vertDownWalk` has zero upward, leftward, and rightward steps. -/
lemma stepCounts_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    upStepCount (vertDownWalk c hr) = 0 ∧
      leftStepCount (vertDownWalk c hr) = 0 ∧
      rightStepCount (vertDownWalk c hr) = 0 := by
  have hs := stepCounts_horizRightWalk c hr
  simp only [vertDownWalk, upStepCount_copy, leftStepCount_copy, rightStepCount_copy,
    upStepCount_map_swap, leftStepCount_map_swap, rightStepCount_map_swap]
  exact ⟨hs.2.2, hs.1, hs.2.1⟩

/-- `Combinatorics.Grid.vertDownWalk` has zero upward steps. -/
@[simp] lemma upStepCount_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    upStepCount (vertDownWalk c hr) = 0 := (stepCounts_vertDownWalk c hr).1

/-- `Combinatorics.Grid.vertDownWalk` has zero leftward steps. -/
@[simp] lemma leftStepCount_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    leftStepCount (vertDownWalk c hr) = 0 := (stepCounts_vertDownWalk c hr).2.1

/-- `Combinatorics.Grid.vertDownWalk` has zero rightward steps. -/
@[simp] lemma rightStepCount_vertDownWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    rightStepCount (vertDownWalk c hr) = 0 := (stepCounts_vertDownWalk c hr).2.2

/-- Vertical upward grid walk from `(r₂, c)` to `(r₁, c)` when `r₁ ≤ r₂`. -/
def vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    (rectGridGraph m n).Walk (r₂, c) (r₁, c) :=
  (vertDownWalk c hr).reverse

/-- Membership in the support of `Combinatorics.Grid.vertUpWalk`. -/
lemma mem_support_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂)
    (u : Fin m × Fin n) :
    u ∈ (vertUpWalk c hr).support ↔ u.2 = c ∧ r₁ ≤ u.1 ∧ u.1 ≤ r₂ := by
  rw [vertUpWalk, SimpleGraph.Walk.support_reverse, List.mem_reverse, mem_support_vertDownWalk]

/-- Edge characterization for `Combinatorics.Grid.vertUpWalk`. -/
lemma edges_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂)
    {a b : Fin m × Fin n} (he : s(a, b) ∈ (vertUpWalk c hr).edges) :
    a.2 = c ∧ b.2 = c ∧ ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1) := by
  rw [vertUpWalk, SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  exact edges_vertDownWalk c hr he

/-- `Combinatorics.Grid.vertUpWalk` has zero downward, leftward, and rightward steps. -/
lemma stepCounts_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    downStepCount (vertUpWalk c hr) = 0 ∧
      leftStepCount (vertUpWalk c hr) = 0 ∧
      rightStepCount (vertUpWalk c hr) = 0 := by
  have hs := stepCounts_vertDownWalk c hr
  simp only [vertUpWalk, downStepCount_reverse, leftStepCount_reverse, rightStepCount_reverse]
  exact ⟨hs.1, hs.2.2, hs.2.1⟩

/-- `Combinatorics.Grid.vertUpWalk` has zero downward steps. -/
@[simp] lemma downStepCount_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    downStepCount (vertUpWalk c hr) = 0 := (stepCounts_vertUpWalk c hr).1

/-- `Combinatorics.Grid.vertUpWalk` has zero leftward steps. -/
@[simp] lemma leftStepCount_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    leftStepCount (vertUpWalk c hr) = 0 := (stepCounts_vertUpWalk c hr).2.1

/-- `Combinatorics.Grid.vertUpWalk` has zero rightward steps. -/
@[simp] lemma rightStepCount_vertUpWalk {m n : ℕ} (c : Fin n) {r₁ r₂ : Fin m} (hr : r₁ ≤ r₂) :
    rightStepCount (vertUpWalk c hr) = 0 := (stepCounts_vertUpWalk c hr).2.2

end AxisAlignedWalks

section SquareGridCoverConstruction

/-- First family of $(+, +)$-monotone covering paths $P_i$ ($0 \le i < \lfloor k / 3 \rfloor$)
on the square grid $\Gamma_{k, k}$: $(i, 0) \to (i, 2q - 1 - i) \to (2q + i, 2q - 1 - i) \to
(2q + i, 3q - 1)$, where $q = \lfloor k / 3 \rfloor$. -/
def gridPWalk (k : ℕ) (i : Fin (k / 3)) :
    (rectGridGraph k k).Walk
      (⟨i.val, by have := i.isLt; omega⟩, ⟨0, by have := i.isLt; omega⟩)
      (⟨2 * (k / 3) + i.val, by have := i.isLt; omega⟩,
        ⟨3 * (k / 3) - 1, by have := i.isLt; omega⟩) :=
  let r₁ : Fin k := ⟨i.val, by have := i.isLt; omega⟩
  let r₂ : Fin k := ⟨2 * (k / 3) + i.val, by have := i.isLt; omega⟩
  let c₀ : Fin k := ⟨0, by have := i.isLt; omega⟩
  let c₁ : Fin k := ⟨2 * (k / 3) - 1 - i.val, by have := i.isLt; omega⟩
  let c₂ : Fin k := ⟨3 * (k / 3) - 1, by have := i.isLt; omega⟩
  have hr : r₁ ≤ r₂ := Fin.mk_le_mk.mpr (by omega)
  have hc₁ : c₀ ≤ c₁ := Fin.mk_le_mk.mpr (by have := i.isLt; omega)
  have hc₂ : c₁ ≤ c₂ := Fin.mk_le_mk.mpr (by have := i.isLt; omega)
  ((horizRightWalk r₁ hc₁).append (vertDownWalk c₁ hr)).append (horizRightWalk r₂ hc₂)

/-- Second family of $(+, -)$-monotone covering paths $Q_j$ ($0 \le j < \lfloor k / 3 \rfloor$) on
$\Gamma_{k, k}$, obtained by quarter-turn rotation of $P_j$ inside $[0, 3q)^2$:
$(3q - 1, j) \to (q + j, j) \to (q + j, 2q + j) \to (0, 2q + j)$. -/
def gridQWalk (k : ℕ) (j : Fin (k / 3)) :
    (rectGridGraph k k).Walk
      (⟨3 * (k / 3) - 1, by have := j.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩)
      (⟨0, by have := j.isLt; omega⟩, ⟨2 * (k / 3) + j.val, by have := j.isLt; omega⟩) :=
  let r₀ : Fin k := ⟨0, by have := j.isLt; omega⟩
  let r₁ : Fin k := ⟨k / 3 + j.val, by have := j.isLt; omega⟩
  let r₂ : Fin k := ⟨3 * (k / 3) - 1, by have := j.isLt; omega⟩
  let c₁ : Fin k := ⟨j.val, by have := j.isLt; omega⟩
  let c₂ : Fin k := ⟨2 * (k / 3) + j.val, by have := j.isLt; omega⟩
  have hr₁ : r₁ ≤ r₂ := Fin.mk_le_mk.mpr (by have := j.isLt; omega)
  have hr₂ : r₀ ≤ r₁ := Fin.mk_le_mk.mpr (by omega)
  have hc : c₁ ≤ c₂ := Fin.mk_le_mk.mpr (by omega)
  ((vertUpWalk c₁ hr₁).append (horizRightWalk r₁ hc)).append (vertUpWalk c₂ hr₂)

/-- Outer boundary L-shaped $(+, -)$-monotone paths $L_t$ ($3 \lfloor k / 3 \rfloor \le t < k$):
$(t, 0) \to (t, t) \to (0, t)$, covering the remaining border shells outside $[0, 3q)^2$. -/
def gridLWalk (k : ℕ) (t : Fin (k % 3)) :
    (rectGridGraph k k).Walk
      (⟨3 * (k / 3) + t.val, by have := t.isLt; omega⟩, ⟨0, by have := t.isLt; omega⟩)
      (⟨0, by have := t.isLt; omega⟩, ⟨3 * (k / 3) + t.val, by have := t.isLt; omega⟩) :=
  let idx : Fin k := ⟨3 * (k / 3) + t.val, by have := t.isLt; omega⟩
  let z : Fin k := ⟨0, by have := t.isLt; omega⟩
  have hle : z ≤ idx := Fin.mk_le_mk.mpr (Nat.zero_le _)
  (horizRightWalk idx hle).append (vertUpWalk idx hle)

/-- Every `Combinatorics.Grid.gridPWalk` is $(+, +)$-monotone (hence a geodesic). -/
theorem isMonotonePPWalk_gridPWalk (k : ℕ) (i : Fin (k / 3)) :
    IsMonotonePPWalk (gridPWalk k i) := by
  simp [gridPWalk]

/-- Every `Combinatorics.Grid.gridQWalk` is $(+, -)$-monotone (hence a geodesic). -/
theorem isMonotonePMWalk_gridQWalk (k : ℕ) (j : Fin (k / 3)) :
    IsMonotonePMWalk (gridQWalk k j) := by
  simp [gridQWalk]

/-- Every `Combinatorics.Grid.gridLWalk` is $(+, -)$-monotone (hence a geodesic). -/
theorem isMonotonePMWalk_gridLWalk (k : ℕ) (t : Fin (k % 3)) :
    IsMonotonePMWalk (gridLWalk k t) := by
  simp [gridLWalk]

/-- Coordinate membership characterization for `Combinatorics.Grid.gridPWalk`. -/
lemma mem_support_gridPWalk_iff (k : ℕ) (i : Fin (k / 3)) (u : Fin k × Fin k) :
    u ∈ (gridPWalk k i).support ↔
      ((u.1 : ℕ) = i.val ∧ (u.2 : ℕ) ≤ 2 * (k / 3) - 1 - i.val) ∨
      ((u.2 : ℕ) = 2 * (k / 3) - 1 - i.val ∧
        i.val ≤ (u.1 : ℕ) ∧ (u.1 : ℕ) ≤ 2 * (k / 3) + i.val) ∨
      ((u.1 : ℕ) = 2 * (k / 3) + i.val ∧
        2 * (k / 3) - 1 - i.val ≤ (u.2 : ℕ) ∧ (u.2 : ℕ) ≤ 3 * (k / 3) - 1) := by
  simp only [gridPWalk, SimpleGraph.Walk.mem_support_append_iff, mem_support_horizRightWalk,
    mem_support_vertDownWalk, Fin.ext_iff, Fin.le_def]
  omega

/-- Coordinate membership characterization for `Combinatorics.Grid.gridQWalk`. -/
lemma mem_support_gridQWalk_iff (k : ℕ) (j : Fin (k / 3)) (u : Fin k × Fin k) :
    u ∈ (gridQWalk k j).support ↔
      ((u.2 : ℕ) = j.val ∧ k / 3 + j.val ≤ (u.1 : ℕ) ∧ (u.1 : ℕ) ≤ 3 * (k / 3) - 1) ∨
      ((u.1 : ℕ) = k / 3 + j.val ∧ j.val ≤ (u.2 : ℕ) ∧ (u.2 : ℕ) ≤ 2 * (k / 3) + j.val) ∨
      ((u.2 : ℕ) = 2 * (k / 3) + j.val ∧ (u.1 : ℕ) ≤ k / 3 + j.val) := by
  simp only [gridQWalk, SimpleGraph.Walk.mem_support_append_iff, mem_support_vertUpWalk,
    mem_support_horizRightWalk, Fin.ext_iff, Fin.le_def]
  omega

/-- Coordinate membership characterization for `Combinatorics.Grid.gridLWalk`. -/
lemma mem_support_gridLWalk_iff (k : ℕ) (t : Fin (k % 3)) (u : Fin k × Fin k) :
    u ∈ (gridLWalk k t).support ↔
      ((u.1 : ℕ) = 3 * (k / 3) + t.val ∧ (u.2 : ℕ) ≤ 3 * (k / 3) + t.val) ∨
      ((u.2 : ℕ) = 3 * (k / 3) + t.val ∧ (u.1 : ℕ) ≤ 3 * (k / 3) + t.val) := by
  simp only [gridLWalk, SimpleGraph.Walk.mem_support_append_iff, mem_support_horizRightWalk,
    mem_support_vertUpWalk, Fin.ext_iff, Fin.le_def]
  omega

/-- Pairwise vertex-disjointness of the $P_i$ family. -/
theorem disjoint_gridPWalk (k : ℕ) {i₁ i₂ : Fin (k / 3)} (hne : i₁ ≠ i₂)
    (u : Fin k × Fin k) :
    u ∈ (gridPWalk k i₁).support → u ∉ (gridPWalk k i₂).support := by
  rw [mem_support_gridPWalk_iff, mem_support_gridPWalk_iff]
  intro h1 h2
  have hne' : i₁.val ≠ i₂.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Pairwise vertex-disjointness of the $Q_j$ family. -/
theorem disjoint_gridQWalk (k : ℕ) {j₁ j₂ : Fin (k / 3)} (hne : j₁ ≠ j₂)
    (u : Fin k × Fin k) :
    u ∈ (gridQWalk k j₁).support → u ∉ (gridQWalk k j₂).support := by
  rw [mem_support_gridQWalk_iff, mem_support_gridQWalk_iff]
  intro h1 h2
  have hne' : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Pairwise vertex-disjointness of the border $L_t$ family. -/
theorem disjoint_gridLWalk (k : ℕ) {t₁ t₂ : Fin (k % 3)} (hne : t₁ ≠ t₂)
    (u : Fin k × Fin k) :
    u ∈ (gridLWalk k t₁).support → u ∉ (gridLWalk k t₂).support := by
  rw [mem_support_gridLWalk_iff, mem_support_gridLWalk_iff]
  intro h1 h2
  have hne' : t₁.val ≠ t₂.val := fun h ↦ hne (Fin.ext h)
  omega

/-- Vertex-disjointness between $Q_j$ (which lies in $[0, 3q)^2$) and $L_t$ (which lies on
$\max(r, c) \ge 3q$). -/
theorem disjoint_gridQWalk_gridLWalk (k : ℕ) (j : Fin (k / 3)) (t : Fin (k % 3))
    (u : Fin k × Fin k) :
    u ∈ (gridQWalk k j).support → u ∉ (gridLWalk k t).support := by
  rw [mem_support_gridQWalk_iff, mem_support_gridLWalk_iff]
  intro hQ hL
  omega

/-- Vertex-disjointness between $P_i$ and $L_t$. -/
theorem disjoint_gridPWalk_gridLWalk (k : ℕ) (i : Fin (k / 3)) (t : Fin (k % 3))
    (u : Fin k × Fin k) :
    u ∈ (gridPWalk k i).support → u ∉ (gridLWalk k t).support := by
  rw [mem_support_gridPWalk_iff, mem_support_gridLWalk_iff]
  intro hP hL
  omega

/-- Edge-disjointness between any `gridPWalk` and any `gridQWalk`: horizontal edges of `P_i` lie in
rows $< q$ or $\ge 2q$ while those of `Q_j` lie in rows $[q, 2q)$; vertical edges of `P_i` lie in
columns $[q, 2q)$ while those of `Q_j` lie in columns $< q$ or $\ge 2q$. -/
theorem edges_disjoint_gridPWalk_gridQWalk (k : ℕ) (i j : Fin (k / 3))
    {e : Sym2 (Fin k × Fin k)} :
    e ∈ (gridPWalk k i).edges → e ∉ (gridQWalk k j).edges := by
  intro heP heQ
  rcases e with ⟨a, b⟩
  have hp : (a.1 = b.1 ∧ ((a.1 : ℕ) < k / 3 ∨ 2 * (k / 3) ≤ (a.1 : ℕ)) ∧
        ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2)) ∨
      (a.2 = b.2 ∧ k / 3 ≤ (a.2 : ℕ) ∧ (a.2 : ℕ) < 2 * (k / 3) ∧
        ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1)) := by
    simp only [gridPWalk, SimpleGraph.Walk.edges_append, List.mem_append] at heP
    rcases heP with (h | h) | h
    · have hc := edges_horizRightWalk _ _ h
      exact Or.inl ⟨hc.1.trans hc.2.1.symm, Or.inl (by simp only [hc.1]; omega), hc.2.2⟩
    · have hc := edges_vertDownWalk _ _ h
      exact Or.inr ⟨hc.1.trans hc.2.1.symm,
        by simp only [hc.1]; omega, by simp only [hc.1]; omega, hc.2.2⟩
    · have hc := edges_horizRightWalk _ _ h
      exact Or.inl ⟨hc.1.trans hc.2.1.symm, Or.inr (by simp only [hc.1]; omega), hc.2.2⟩
  have hq : (a.1 = b.1 ∧ k / 3 ≤ (a.1 : ℕ) ∧ (a.1 : ℕ) < 2 * (k / 3) ∧
        ((a.2 : ℕ) + 1 = b.2 ∨ (b.2 : ℕ) + 1 = a.2)) ∨
      (a.2 = b.2 ∧ ((a.2 : ℕ) < k / 3 ∨ 2 * (k / 3) ≤ (a.2 : ℕ)) ∧
        ((a.1 : ℕ) + 1 = b.1 ∨ (b.1 : ℕ) + 1 = a.1)) := by
    simp only [gridQWalk, SimpleGraph.Walk.edges_append, List.mem_append] at heQ
    rcases heQ with (h | h) | h
    · have hc := edges_vertUpWalk _ _ h
      exact Or.inr ⟨hc.1.trans hc.2.1.symm, Or.inl (by simp only [hc.1]; omega), hc.2.2⟩
    · have hc := edges_horizRightWalk _ _ h
      exact Or.inl ⟨hc.1.trans hc.2.1.symm,
        by simp only [hc.1]; omega, by simp only [hc.1]; omega, hc.2.2⟩
    · have hc := edges_vertUpWalk _ _ h
      exact Or.inr ⟨hc.1.trans hc.2.1.symm, Or.inr (by simp only [hc.1]; omega), hc.2.2⟩
  rcases hp with ⟨h1, _, h2⟩ | ⟨h2, _, _, h1⟩ <;>
    rcases hq with ⟨h1', _, _, h2'⟩ | ⟨h2', _, h1'⟩
  · omega
  · have := congrArg Fin.val h1; have := congrArg Fin.val h2'; omega
  · have := congrArg Fin.val h2; have := congrArg Fin.val h1'; omega
  · omega

/-- Edge-disjointness between any `gridPWalk` and any `gridLWalk`. -/
theorem edges_disjoint_gridPWalk_gridLWalk (k : ℕ) (i : Fin (k / 3)) (t : Fin (k % 3))
    {e : Sym2 (Fin k × Fin k)} (heP : e ∈ (gridPWalk k i).edges) :
    e ∉ (gridLWalk k t).edges := by
  rcases e with ⟨a, b⟩
  intro heL
  exact disjoint_gridPWalk_gridLWalk k i t a
    (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ heP)
    (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ heL)

/-- Every cell of $\mathrm{Fin}\,k \times \mathrm{Fin}\,k$ is visited by at least one member of the
explicit cover `{gridPWalk, gridQWalk, gridLWalk}`. -/
theorem exists_mem_square_cover (k : ℕ) (u : Fin k × Fin k) :
    (∃ i : Fin (k / 3), u ∈ (gridPWalk k i).support) ∨
      (∃ j : Fin (k / 3), u ∈ (gridQWalk k j).support) ∨
      (∃ t : Fin (k % 3), u ∈ (gridLWalk k t).support) := by
  rcases u with ⟨⟨r, hr⟩, ⟨c, hc⟩⟩
  set q := k / 3
  by_cases hbox : r < 3 * q ∧ c < 3 * q
  · rcases hbox with ⟨hr3, hc3⟩
    by_cases hr1 : r < q
    · by_cases hcr : c ≤ 2 * q - 1 - r
      · left; exact ⟨⟨r, hr1⟩, (mem_support_gridPWalk_iff k ⟨r, hr1⟩ _).mpr (Or.inl ⟨rfl, hcr⟩)⟩
      · by_cases hc2 : c < 2 * q
        · left
          refine ⟨⟨2 * q - 1 - c, by omega⟩, (mem_support_gridPWalk_iff k _ _).mpr ?_⟩
          exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
        · right; left
          refine ⟨⟨c - 2 * q, by omega⟩, (mem_support_gridQWalk_iff k _ _).mpr ?_⟩
          exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
    · by_cases hr2 : r < 2 * q
      · by_cases hcl : c < r - q
        · right; left
          refine ⟨⟨c, by omega⟩, (mem_support_gridQWalk_iff k _ _).mpr ?_⟩
          exact Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩
        · by_cases hcr : c ≤ q + r
          · right; left
            refine ⟨⟨r - q, by omega⟩, (mem_support_gridQWalk_iff k _ _).mpr ?_⟩
            exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
          · right; left
            refine ⟨⟨c - 2 * q, by omega⟩, (mem_support_gridQWalk_iff k _ _).mpr ?_⟩
            exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)
      · by_cases hcr : 4 * q - 1 - r ≤ c
        · left
          refine ⟨⟨r - 2 * q, by omega⟩, (mem_support_gridPWalk_iff k _ _).mpr ?_⟩
          exact Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
        · by_cases hcq : q ≤ c
          · left
            refine ⟨⟨2 * q - 1 - c, by omega⟩, (mem_support_gridPWalk_iff k _ _).mpr ?_⟩
            exact Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
          · right; left
            refine ⟨⟨c, by omega⟩, (mem_support_gridQWalk_iff k _ _).mpr ?_⟩
            exact Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  · right; right
    by_cases hrc : c ≤ r
    · have ht : r - 3 * q < k % 3 := by omega
      refine ⟨⟨r - 3 * q, ht⟩, (mem_support_gridLWalk_iff k ⟨r - 3 * q, ht⟩ _).mpr ?_⟩
      exact Or.inl ⟨by dsimp; omega, by dsimp; omega⟩
    · have ht : c - 3 * q < k % 3 := by omega
      refine ⟨⟨c - 3 * q, ht⟩, (mem_support_gridLWalk_iff k ⟨c - 3 * q, ht⟩ _).mpr ?_⟩
      exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩

/-- **Upper Bound on the Square-Grid Isometric Path Number**: for every $k \in \mathbb{N}$,
`SimpleGraph.isometricPathNum` $(\Gamma_{k, k}) \le (2k + 2) / 3 = \lceil 2k / 3 \rceil$. -/
theorem isometricPathNum_rectGridGraph_square_le (k : ℕ) :
    (rectGridGraph k k).isometricPathNum ≤ (2 * k + 2) / 3 := by
  let ι := Fin (k / 3) ⊕ Fin (k / 3) ⊕ Fin (k % 3)
  let f : ι → Σ u v : Fin k × Fin k, (rectGridGraph k k).Walk u v := fun x ↦
    match x with
    | .inl i => ⟨_, _, gridPWalk k i⟩
    | .inr (.inl j) => ⟨_, _, gridQWalk k j⟩
    | .inr (.inr t) => ⟨_, _, gridLWalk k t⟩
  have hgeo : ∀ x : ι, (f x).2.2.IsGeodesic := by
    rintro (i | j | t)
    · exact (isMonotonePPWalk_gridPWalk k i).isGeodesic
    · exact (isMonotonePMWalk_gridQWalk k j).isGeodesic
    · exact (isMonotonePMWalk_gridLWalk k t).isGeodesic
  have hcov : ∀ u : Fin k × Fin k, ∃ x : ι, u ∈ (f x).2.2.support := by
    intro u
    rcases exists_mem_square_cover k u with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨t, ht⟩
    · exact ⟨.inl i, hi⟩
    · exact ⟨.inr (.inl j), hj⟩
    · exact ⟨.inr (.inr t), ht⟩
  have hcard : Fintype.card ι = (2 * k + 2) / 3 := by
    simp only [ι, Fintype.card_sum, Fintype.card_fin]
    omega
  exact hcard ▸ SimpleGraph.isometricPathNum_le_card_of_indexed f hgeo hcov

end SquareGridCoverConstruction

end Combinatorics.Grid
