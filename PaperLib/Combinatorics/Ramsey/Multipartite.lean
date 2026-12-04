module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.Combinatorics.Ramsey.MultipartiteRamsey.Defs
public import PaperLib.Combinatorics.SimpleGraph.GallaiEdmonds

import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
import PaperLib.Combinatorics.Ramsey.StahlMatching
import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Multipartite Ramsey Theory for Matchings and Odd Cycles

This module develops reusable two-color multipartite Ramsey criteria on Mathlib's complete
equipartite graphs `SimpleGraph.completeEquipartiteGraph j t` ($K_{j \times t}$) and
`PaperLib.SimpleGraph.multipartiteRamseyNumber₂`, matching and odd-cycle containment/avoidance
criteria, and general bipartite and three-vertex-cover lower bounds:

1. **Subgraph characterizations, host monotonicity, and avoidance bounds**: spanning-subgraph
   characterizations `PaperLib.SimpleGraph.isEdgeRamsey₂_iff_forall_le` and
   `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_iff_subgraph`, host monotonicity
   `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_mono_right` and
   `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_mono_left`, the avoidance lower
   bound `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber₂_of_avoid`, and the exact sandwich
   evaluation `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_coe_of_bounds`.
2. **Matching–containment bridge**: exact equivalence between `cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G`
   and `G.HasMatchingOfSize n`, Gallai–Edmonds `maxMatchedOn` characterization, and support-size
   avoidance.
3. **Odd-cycle avoidance and `C₇` forcing/avoidance criteria**: bipartite avoidance of odd cycles,
   three-vertex independent-cover avoidance of `cycleGraph 7`, Dirac forcing of `cycleGraph 7`
   on 7 vertices and induced subsets, and the general complete-multipartite `C₇`-forcing criterion.
4. **General multipartite lower bounds**: `m_j(n K_2, C_{2m+3}) = ⊤` for `j ≤ 2`, the bipartite
   lower bound `(j - 1) * t₀ < 2 * n → (t₀ : ℕ∞) < m_j(n K_2, C_{2m+3})`, and the three-cover
   lower bound `j * t₀ - 3 < 2 * n → (t₀ : ℕ∞) < m_j(n K_2, C_7)`.

## Main results

- `PaperLib.SimpleGraph.isEdgeRamsey₂_iff_forall_le`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_iff_subgraph`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_mono_right`,
  `PaperLib.SimpleGraph.isEdgeRamsey₂_completeEquipartiteGraph_mono_left`,
  `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber₂_of_avoid`,
  `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_eq_coe_of_bounds`.
- `PaperLib.SimpleGraph.cliqueUnion_two_isContained_iff_hasMatchingOfSize`,
  `PaperLib.SimpleGraph.not_cliqueUnion_two_isContained_iff_maxMatchedOn_lt`,
  `PaperLib.SimpleGraph.not_cliqueUnion_two_isContained_of_support_card_lt`.
- `PaperLib.SimpleGraph.not_cycleGraph_odd_isContained_of_isBipartite`,
  `PaperLib.SimpleGraph.not_cycleGraph_seven_isContained_of_indep_cover`,
  `PaperLib.SimpleGraph.cycleGraph_isContained_of_dirac`,
  `PaperLib.SimpleGraph.cycleGraph_seven_isContained_of_dirac`,
  `PaperLib.SimpleGraph.cycleGraph_seven_isContained_induce_of_dirac`,
  `PaperLib.SimpleGraph.cycleGraph_seven_isContained_of_completeMultipartite`.
- `PaperLib.SimpleGraph.multipartiteRamseyNumber₂_le_two_eq_top_of_odd_cycle`,
  `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber₂_bipartite`,
  `PaperLib.SimpleGraph.coe_lt_multipartiteRamseyNumber₂_three_cover`.

## References

- Béla Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007. DOI: `10.1007/978-1-84628-970-5`.
- P. Erdős and T. Gallai, *On maximal paths and circuits of graphs*, Acta Mathematica Academiae
  Scientiarum Hungaricae 10 (1959), 337–356. DOI: `10.1007/bf02024498`.
- Yoshiharu Kohayakawa, Miklós Simonovits, and Jozef Skokan, *The 3-colored Ramsey number of odd
  cycles*, Electronic Notes in Discrete Mathematics 19 (2005), 397–402.
  DOI: `10.1016/j.endm.2005.05.053`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Subgraph Characterizations, Host Monotonicity, and Avoidance Bounds -/

section MultipartiteRamseyAPI

private lemma labelGraph_one_eq_sdiff {V : Type*} {K : SimpleGraph V}
    (C : K.EdgeLabeling (Fin 2)) :
    C.labelGraph 1 = K \ C.labelGraph 0 := by
  ext u v
  rw [sdiff_adj, EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
  constructor
  · rintro ⟨hK, hC⟩
    refine ⟨hK, ?_⟩
    rintro ⟨_, h0⟩
    exact one_ne_zero (hC.symm.trans h0)
  · rintro ⟨hK, hnot⟩
    refine ⟨hK, ?_⟩
    have hne : C ⟨s(u, v), hK⟩ ≠ 0 := fun h0 ↦ hnot ⟨hK, h0⟩
    omega

/-- Two-color edge-Ramsey characterization on an arbitrary host graph `K`: `K.IsEdgeRamsey₂ H₀ H₁`
holds if and only if every spanning subgraph `G ≤ K` satisfies `H₀ ⊑ G ∨ H₁ ⊑ (K \ G)`. -/
theorem isEdgeRamsey₂_iff_forall_le {V W₀ W₁ : Type*} {K : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    K.IsEdgeRamsey₂ H₀ H₁ ↔ ∀ G ≤ K, H₀ ⊑ G ∨ H₁ ⊑ (K \ G) := by
  rw [isEdgeRamsey₂_iff]
  constructor
  · intro h G hGK
    classical
    let C : K.EdgeLabeling (Fin 2) :=
      EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1) fun u v _ ↦ by
        simp [G.adj_comm]
    have h0 : C.labelGraph 0 = G := by
      ext u v
      rw [EdgeLabeling.labelGraph_adj]
      constructor
      · rintro ⟨hK, hC⟩
        change C.get u v hK = 0 at hC
        rw [EdgeLabeling.get_mk] at hC
        by_contra hnot
        simp [hnot] at hC
      · intro hadj
        refine ⟨hGK hadj, ?_⟩
        change C.get u v (hGK hadj) = 0
        rw [EdgeLabeling.get_mk]
        simp [hadj]
    have h1 : C.labelGraph 1 = K \ G := by
      rw [labelGraph_one_eq_sdiff, h0]
    simpa only [h0, h1] using h C
  · intro h C
    have hres := h (C.labelGraph 0) (EdgeLabeling.labelGraph_le C)
    rwa [← labelGraph_one_eq_sdiff] at hres

/-- Subgraph characterization of `IsEdgeRamsey₂` on `completeEquipartiteGraph j t`: it holds if
and only if every subgraph `G ≤ completeEquipartiteGraph j t` satisfies
`H₀ ⊑ G ∨ H₁ ⊑ (completeEquipartiteGraph j t \ G)`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_iff_subgraph {j t : ℕ} {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁ ↔
      ∀ G ≤ completeEquipartiteGraph j t,
        H₀ ⊑ G ∨ H₁ ⊑ (completeEquipartiteGraph j t \ G) :=
  isEdgeRamsey₂_iff_forall_le

/-- Right monotonicity of `IsEdgeRamsey₂` on `completeEquipartiteGraph`: increasing the part size
`t ≤ t'` preserves `IsEdgeRamsey₂`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_mono_right {j t t' : ℕ} {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (htt' : t ≤ t')
    (h : (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁) :
    (completeEquipartiteGraph j t').IsEdgeRamsey₂ H₀ H₁ :=
  (completeEquipartiteGraph_isContained_mono le_rfl htt').isEdgeRamsey₂ h

/-- Left monotonicity of `IsEdgeRamsey₂` on `completeEquipartiteGraph`: increasing the number of
parts `j ≤ j'` preserves `IsEdgeRamsey₂`. -/
theorem isEdgeRamsey₂_completeEquipartiteGraph_mono_left {j j' t : ℕ} {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (hjj' : j ≤ j')
    (h : (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁) :
    (completeEquipartiteGraph j' t).IsEdgeRamsey₂ H₀ H₁ :=
  (completeEquipartiteGraph_isContained_mono hjj' le_rfl).isEdgeRamsey₂ h

/-- Avoidance lower bound for `multipartiteRamseyNumber₂`: if a subgraph
`G ≤ completeEquipartiteGraph j t₀` avoids `H₀` while `completeEquipartiteGraph j t₀ \ G`
avoids `H₁`, then `(t₀ : ℕ∞) < multipartiteRamseyNumber₂ j H₀ H₁`. -/
theorem coe_lt_multipartiteRamseyNumber₂_of_avoid {j t₀ : ℕ} {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    {G : SimpleGraph (Fin j × Fin t₀)} (hGK : G ≤ completeEquipartiteGraph j t₀)
    (h₀ : ¬ H₀ ⊑ G) (h₁ : ¬ H₁ ⊑ (completeEquipartiteGraph j t₀ \ G)) :
    (t₀ : ℕ∞) < multipartiteRamseyNumber₂ j H₀ H₁ := by
  rw [coe_lt_multipartiteRamseyNumber₂_iff, isEdgeRamsey₂_completeEquipartiteGraph_iff_subgraph]
  push Not
  exact ⟨G, hGK, not_nonempty_iff.mp h₀, not_nonempty_iff.mp h₁⟩

/-- Exact evaluation of `multipartiteRamseyNumber₂` from matching upper and lower bounds: if
`1 ≤ t`, `completeEquipartiteGraph j t` is edge-Ramsey for `(H₀, H₁)`, and
`((t - 1 : ℕ) : ℕ∞) < multipartiteRamseyNumber₂ j H₀ H₁`, then
`multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞)`. -/
theorem multipartiteRamseyNumber₂_eq_coe_of_bounds {j t : ℕ} {W₀ W₁ : Type*}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (ht : 1 ≤ t) (hupper : (completeEquipartiteGraph j t).IsEdgeRamsey₂ H₀ H₁)
    (hlower : ((t - 1 : ℕ) : ℕ∞) < multipartiteRamseyNumber₂ j H₀ H₁) :
    multipartiteRamseyNumber₂ j H₀ H₁ = (t : ℕ∞) :=
  (multipartiteRamseyNumber₂_eq_coe_iff_of_one_le ht).mpr
    ⟨hupper, coe_lt_multipartiteRamseyNumber₂_iff.mp hlower⟩

end MultipartiteRamseyAPI

/-! ### 2. Matching–Containment Bridge -/

section MatchingContainmentBridge

/-- Containment of the canonical `n`-edge matching graph `cliqueUnion (fun _ : Fin n ↦ 2)` in `G`
is equivalent to `G.HasMatchingOfSize n`. -/
theorem cliqueUnion_two_isContained_iff_hasMatchingOfSize {V : Type*} {G : SimpleGraph V}
    {n : ℕ} :
    cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G ↔ G.HasMatchingOfSize n := by
  rw [cliqueUnion_two_isContained_iff, hasMatchingOfSize_iff]
  constructor
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    classical
    have hinj : Function.Injective (fun i : Fin n ↦ s(f i, g i)) := by
      intro i j hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hf h1
      · exact absurd h1 (hfg i j)
    refine ⟨Finset.univ.image (fun i : Fin n ↦ s(f i, g i)), ⟨?_, ?_⟩, ?_⟩
    · intro e he
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he) with ⟨i, -, rfl⟩
      exact hadj i
    · intro e₁ he₁ e₂ he₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₁) with ⟨i, -, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp he₂) with ⟨j, -, rfl⟩
      have hij : i ≠ j := fun h ↦ hne (congrArg (fun k ↦ s(f k, g k)) h)
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hv₂ with h2 | h2
      · exact hij (hf h2)
      · exact hfg i j h2
      · exact hfg j i h2.symm
      · exact hij (hg h2)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rintro ⟨M, hM, hcard⟩
    let e : Fin n ≃ M := (Finset.equivFinOfCardEq hcard).symm
    have hpair : ∀ x : M, ∃ u v : V, x.1 = s(u, v) ∧ G.Adj u v := by
      rintro ⟨m, hm⟩
      induction m using Sym2.ind with | _ u v =>
      exact ⟨u, v, rfl, hM.1 hm⟩
    let f : Fin n → V := fun i ↦ (hpair (e i)).choose
    let g : Fin n → V := fun i ↦ (hpair (e i)).choose_spec.choose
    have hfg_spec : ∀ i, (e i : Sym2 V) = s(f i, g i) ∧ G.Adj (f i) (g i) :=
      fun i ↦ (hpair (e i)).choose_spec.choose_spec
    refine ⟨f, g, ?_, ?_, ?_, fun i ↦ (hfg_spec i).2⟩
    · intro i j hij
      have hEq := hM.eq_of_mem (e i).2 (e j).2
        ((hfg_spec i).1 ▸ Sym2.mem_mk_left (f i) (g i))
        (hij ▸ (hfg_spec j).1 ▸ Sym2.mem_mk_left (f j) (g j))
      exact e.injective (Subtype.ext hEq)
    · intro i j hij
      have hEq := hM.eq_of_mem (e i).2 (e j).2
        ((hfg_spec i).1 ▸ Sym2.mem_mk_right (f i) (g i))
        (hij ▸ (hfg_spec j).1 ▸ Sym2.mem_mk_right (f j) (g j))
      exact e.injective (Subtype.ext hEq)
    · intro i j hij
      have hEq := hM.eq_of_mem (e i).2 (e j).2
        ((hfg_spec i).1 ▸ Sym2.mem_mk_left (f i) (g i))
        (hij ▸ (hfg_spec j).1 ▸ Sym2.mem_mk_right (f j) (g j))
      have hij' : i = j := e.injective (Subtype.ext hEq)
      exact G.ne_of_adj (hfg_spec i).2 (hij.trans (congrArg g hij'.symm))

/-- A finite graph `G` avoids `cliqueUnion (fun _ : Fin n ↦ 2)` if and only if its maximum
matched vertex count `G.maxMatchedOn Finset.univ` is strictly less than `2 * n`. -/
theorem not_cliqueUnion_two_isContained_iff_maxMatchedOn_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n : ℕ} :
    ¬ cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G ↔ G.maxMatchedOn Finset.univ < 2 * n := by
  rw [cliqueUnion_two_isContained_iff_hasMatchingOfSize, hasMatchingOfSize_iff_le_maxMatchingSize,
    ← G.two_mul_maxMatchingSize_eq_maxMatchedOn]
  omega

/-- Support-size matching avoidance criterion: if every edge of `G` has both endpoints inside
`S : Finset V` and `S.card < 2 * n`, then `G` avoids `cliqueUnion (fun _ : Fin n ↦ 2)`. -/
theorem not_cliqueUnion_two_isContained_of_support_card_lt {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {n : ℕ} (hcard : S.card < 2 * n)
    (hsupp : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S) :
    ¬ cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G := by
  rw [cliqueUnion_two_isContained_iff]
  rintro ⟨f, g, hf, hg, hfg, hadj⟩
  let φ : Fin n ⊕ Fin n → S :=
    Sum.elim (fun i ↦ ⟨f i, (hsupp (f i) (g i) (hadj i)).1⟩)
      (fun i ↦ ⟨g i, (hsupp (f i) (g i) (hadj i)).2⟩)
  have hφ : Function.Injective φ := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (hf (congrArg Subtype.val h))
    · exact False.elim (hfg i j (congrArg Subtype.val h))
    · exact False.elim (hfg j i (congrArg Subtype.val h).symm)
    · exact congrArg Sum.inr (hg (congrArg Subtype.val h))
  have hle := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hle
  omega

end MatchingContainmentBridge

/-! ### 3. Odd-Cycle Avoidance and `C₇` Forcing / Avoidance Criteria -/

section CycleAvoidanceAndForcing

/-- Every bipartite graph avoids every odd cycle `cycleGraph (2 * m + 3)`. -/
theorem not_cycleGraph_odd_isContained_of_isBipartite {V : Type*} {G : SimpleGraph V}
    (hG : G.IsBipartite) (m : ℕ) : ¬ cycleGraph (2 * m + 3) ⊑ G := by
  obtain ⟨c⟩ := hG
  rintro ⟨f⟩
  exact not_isBipartite_cycleGraph_odd m ⟨c.comp f.toHom⟩

/-- Three-vertex independent-cover avoidance criterion for `C₇`: if `S : Finset V` has
`S.card ≤ 3` and `Sᶜ` is an independent set of `G`, then `G` avoids `cycleGraph 7`. -/
theorem not_cycleGraph_seven_isContained_of_indep_cover {V : Type*} {G : SimpleGraph V}
    {S : Finset V} (hS : S.card ≤ 3) (hind : G.IsIndepSet (Sᶜ : Set V)) :
    ¬ cycleGraph 7 ⊑ G := by
  classical
  rintro ⟨f⟩
  let T : Finset (Fin 7) := Finset.univ.filter fun i ↦ f i ∉ S
  have hTcomp : (Finset.univ \ T).image f ⊆ S := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    have hiT := (Finset.mem_sdiff.mp hi).2
    simpa [T] using hiT
  have hdiff : (Finset.univ \ T).card ≤ 3 := by
    calc (Finset.univ \ T).card
        = ((Finset.univ \ T).image f).card := (Finset.card_image_of_injective _ f.injective).symm
      _ ≤ S.card := Finset.card_le_card hTcomp
      _ ≤ 3 := hS
  have hTcard : 4 ≤ T.card := by
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hbad : ∃ i ∈ T, i + 1 ∈ T := by
    by_contra hno
    push Not at hno
    have hdisj : Disjoint T (T.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      exact hno y hy hx1
    have hcard_img : (T.image (· + 1)).card = T.card :=
      Finset.card_image_of_injective _ (add_left_injective 1)
    have hunion : (T ∪ T.image (· + 1)).card ≤ 7 := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_univ (T ∪ T.image (· + 1))
    rw [Finset.card_union_of_disjoint hdisj, hcard_img] at hunion
    omega
  obtain ⟨i, hi, hi1⟩ := hbad
  have hadj : (cycleGraph 7).Adj i (i + 1) := TauCeti.cycleGraph_adj_add_one (by decide) i
  have hfi : f i ∈ (Sᶜ : Set V) := (Finset.mem_filter.mp hi).2
  have hfi1 : f (i + 1) ∈ (Sᶜ : Set V) := (Finset.mem_filter.mp hi1).2
  exact hind hfi hfi1 (f.injective.ne hadj.ne) (f.toHom.map_adj hadj)

/-- Dirac-degree cycle forcing: any finite graph `G` on `3 ≤ Fintype.card V` vertices with
`Fintype.card V ≤ 2 * G.degree v` for all `v : V` contains `cycleGraph (Fintype.card V)`. -/
theorem cycleGraph_isContained_of_dirac {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V)
    (hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    cycleGraph (Fintype.card V) ⊑ G := by
  classical
  exact (isHamiltonian_iff_cycleGraph_isContained hn).mp (isHamiltonian_of_dirac hn hdirac)

/-- Seven-vertex Dirac criterion for `C₇`: any finite graph `G` on `7` vertices with minimum
degree at least `4` contains `cycleGraph 7`. -/
theorem cycleGraph_seven_isContained_of_dirac {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcard : Fintype.card V = 7) (hdeg : ∀ v : V, 4 ≤ G.degree v) :
    cycleGraph 7 ⊑ G := by
  have h := cycleGraph_isContained_of_dirac (G := G) (by omega) fun v ↦ by
    have hv := hdeg v
    omega
  rwa [hcard] at h

/-- Induced-subset Dirac criterion for `C₇`: any `7`-element finset `S : Finset V` in which every
`v ∈ S` has at least `4` neighbors in `S` induces a subgraph containing `cycleGraph 7`. -/
theorem cycleGraph_seven_isContained_induce_of_dirac {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hcard : S.card = 7)
    (hdeg : ∀ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card) :
    cycleGraph 7 ⊑ G.induce (S : Set V) := by
  classical
  refine cycleGraph_seven_isContained_of_dirac (V := (S : Set V))
    (G := G.induce (S : Set V)) (by simpa using hcard) fun ⟨v, hv⟩ ↦ ?_
  have hbij : (G.induce (S : Set V)).degree ⟨v, hv⟩ = (S.filter (G.Adj v)).card := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1)
      (fun w hw ↦ Finset.mem_filter.mpr
        ⟨w.2, (mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ w).mp hw⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
    obtain ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩, (mem_neighborFinset (G.induce (S : Set V)) ⟨v, hv⟩ ⟨w, hwS⟩).mpr hvw, rfl⟩
  rw [hbij]
  exact hdeg v hv

/-- Complete-multipartite `C₇`-forcing criterion: if `R : Finset V` has at least `7` vertices,
is partitioned by `part : V → ι` into at least `3` nonempty parts with all cross-part pairs
adjacent in `G`, and every part intersects `R` in at most `R.card - 4` vertices, then
`cycleGraph 7 ⊑ G`. -/
theorem cycleGraph_seven_isContained_of_completeMultipartite {V ι : Type*} [DecidableEq ι]
    {G : SimpleGraph V} {R : Finset V} (part : V → ι)
    (hadj : ∀ u ∈ R, ∀ v ∈ R, part u ≠ part v → G.Adj u v)
    (hcard : 7 ≤ R.card)
    (hparts : 3 ≤ (R.image part).card)
    (hmax : ∀ i : ι, (R.filter (fun v ↦ part v = i)).card ≤ R.card - 4) :
    cycleGraph 7 ⊑ G := by
  classical
  by_cases hall : ∀ i : ι, (R.filter (fun v ↦ part v = i)).card ≤ 3
  · obtain ⟨R', hR'sub, hR'card⟩ := Finset.exists_subset_card_eq hcard
    have hdirac : cycleGraph 7 ⊑ G.induce (R' : Set V) := by
      refine cycleGraph_seven_isContained_induce_of_dirac hR'card fun v hvR' ↦ ?_
      have hsub_adj : R'.filter (fun w ↦ ¬ part w = part v) ⊆ R'.filter (G.Adj v) := by
        intro w hw
        obtain ⟨hwR', hne⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwR', hadj v (hR'sub hvR') w (hR'sub hwR') (Ne.symm hne)⟩
      have hpart_le : (R'.filter (fun w ↦ part w = part v)).card ≤ 3 :=
        (Finset.card_le_card (Finset.filter_subset_filter _ hR'sub)).trans (hall (part v))
      have hsum := Finset.card_filter_add_card_filter_not (s := R') (p := fun w ↦ part w = part v)
      have hle_deg : 4 ≤ (R'.filter (fun w ↦ ¬ part w = part v)).card := by omega
      exact hle_deg.trans (Finset.card_le_card hsub_adj)
    exact hdirac.trans (Copy.induce G (R' : Set V)).isContained
  · push Not at hall
    obtain ⟨i₁, hi₁⟩ := hall
    let P₁ : Finset V := R.filter (fun v ↦ part v = i₁)
    let Q : Finset V := R \ P₁
    have hP₁_sub : P₁ ⊆ R := Finset.filter_subset _ R
    have hP₁_card : 4 ≤ P₁.card := hi₁
    have hP₁_le : P₁.card ≤ R.card - 4 := hmax i₁
    have hQ_card : 4 ≤ Q.card := by
      rw [Finset.card_sdiff_of_subset hP₁_sub]
      omega
    obtain ⟨a₀, ha₀P₁⟩ := Finset.card_pos.mp (by omega : 0 < P₁.card)
    obtain ⟨a₁, ha₁_erase⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem ha₀P₁]; omega : 0 < (P₁.erase a₀).card)
    have ha₁P₁ : a₁ ∈ P₁ := Finset.mem_of_mem_erase ha₁_erase
    have ha₁₀ : a₁ ≠ a₀ := (Finset.mem_erase.mp ha₁_erase).1
    obtain ⟨a₂, ha₂_erase⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha₁_erase, Finset.card_erase_of_mem ha₀P₁]
      omega : 0 < ((P₁.erase a₀).erase a₁).card)
    have ha₂P₁ : a₂ ∈ P₁ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₂_erase)
    have ha₂₁ : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_erase).1
    have ha₂₀ : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₂_erase)).1
    have himg_sub : R.image part ⊆ insert i₁ (Q.image part) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨v, hvR, rfl⟩
      by_cases hvi₁ : part v = i₁
      · rw [hvi₁]
        exact Finset.mem_insert_self i₁ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨v, ?_, rfl⟩)
        exact Finset.mem_sdiff.mpr ⟨hvR, fun hvP ↦ hvi₁ (Finset.mem_filter.mp hvP).2⟩
    have hQimg_card : 2 ≤ (Q.image part).card := by
      have hle := Finset.card_le_card himg_sub
      have hins := Finset.card_insert_le i₁ (Q.image part)
      omega
    obtain ⟨j₂, hj₂, j₃, hj₃, hj₂₃⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q.image part).card)
    obtain ⟨b₂, hb₂Q, hpb₂⟩ := Finset.mem_image.mp hj₂
    obtain ⟨b₃, hb₃Q, hpb₃⟩ := Finset.mem_image.mp hj₃
    have hpb₂₃ : part b₂ ≠ part b₃ := by rw [hpb₂, hpb₃]; exact hj₂₃
    have hb₂₃ : b₂ ≠ b₃ := fun h ↦ hpb₂₃ (congrArg part h)
    have hb₃_erase : b₃ ∈ Q.erase b₂ := Finset.mem_erase.mpr ⟨hb₂₃.symm, hb₃Q⟩
    have hQrem_card : 2 ≤ ((Q.erase b₂).erase b₃).card := by
      rw [Finset.card_erase_of_mem hb₃_erase, Finset.card_erase_of_mem hb₂Q]
      omega
    obtain ⟨b₀, hb₀_rem, b₁, hb₁_rem, hb₀₁⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((Q.erase b₂).erase b₃).card)
    have hb₀Q : b₀ ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₀_rem)
    have hb₁Q : b₁ ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb₁_rem)
    have hb₀₃ : b₀ ≠ b₃ := (Finset.mem_erase.mp hb₀_rem).1
    have hb₀₂ : b₀ ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb₀_rem)).1
    have hb₁₃ : b₁ ≠ b₃ := (Finset.mem_erase.mp hb₁_rem).1
    have hb₁₂ : b₁ ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb₁_rem)).1
    have hadjPQ : ∀ a ∈ P₁, ∀ b ∈ Q, G.Adj a b := by
      intro a ha b hb
      have haR : a ∈ R := (Finset.mem_filter.mp ha).1
      have hpa : part a = i₁ := (Finset.mem_filter.mp ha).2
      have hbR : b ∈ R := (Finset.mem_sdiff.mp hb).1
      have hpb : part b ≠ i₁ := fun h ↦ (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr ⟨hbR, h⟩)
      exact hadj a haR b hbR (hpa ▸ hpb.symm)
    have hadjb23 : G.Adj b₂ b₃ :=
      hadj b₂ (Finset.mem_sdiff.mp hb₂Q).1 b₃ (Finset.mem_sdiff.mp hb₃Q).1 hpb₂₃
    have hPQ_ne : ∀ {a b}, a ∈ P₁ → b ∈ Q → a ≠ b :=
      fun ha hb hEq ↦ (Finset.mem_sdiff.mp hb).2 (hEq ▸ ha)
    have hnodup : [a₀, b₀, a₁, b₁, a₂, b₂, b₃].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hPQ_ne ha₀P₁ hb₀Q, ha₁₀.symm, hPQ_ne ha₀P₁ hb₁Q, ha₂₀.symm,
          hPQ_ne ha₀P₁ hb₂Q, hPQ_ne ha₀P₁ hb₃Q⟩,
        ⟨(hPQ_ne ha₁P₁ hb₀Q).symm, hb₀₁, (hPQ_ne ha₂P₁ hb₀Q).symm, hb₀₂, hb₀₃⟩,
        ⟨hPQ_ne ha₁P₁ hb₁Q, ha₂₁.symm, hPQ_ne ha₁P₁ hb₂Q, hPQ_ne ha₁P₁ hb₃Q⟩,
        ⟨(hPQ_ne ha₂P₁ hb₁Q).symm, hb₁₂, hb₁₃⟩,
        ⟨hPQ_ne ha₂P₁ hb₂Q, hPQ_ne ha₂P₁ hb₃Q⟩, hb₂₃⟩
    let f : Fin 7 → V
      | 0 => a₀
      | 1 => b₀
      | 2 => a₁
      | 3 => b₁
      | 4 => a₂
      | 5 => b₂
      | 6 => b₃
    have hinj : Function.Injective f := by
      have hget := List.nodup_iff_injective_getElem.mp hnodup
      intro x y hxy
      have hx : x.1 < [a₀, b₀, a₁, b₁, a₂, b₂, b₃].length := x.2
      have hy : y.1 < [a₀, b₀, a₁, b₁, a₂, b₂, b₃].length := y.2
      have helem : [a₀, b₀, a₁, b₁, a₂, b₂, b₃][x.1] = [a₀, b₀, a₁, b₁, a₂, b₂, b₃][y.1] := by
        have hfx : [a₀, b₀, a₁, b₁, a₂, b₂, b₃][x.1] = f x := by fin_cases x <;> rfl
        have hfy : [a₀, b₀, a₁, b₁, a₂, b₂, b₃][y.1] = f y := by fin_cases y <;> rfl
        rw [hfx, hfy, hxy]
      exact Fin.ext (congrArg Fin.val (@hget ⟨x.1, hx⟩ ⟨y.1, hy⟩ helem))
    have hstep : ∀ x : Fin 7, G.Adj (f x) (f (x + 1)) := by
      intro x
      fin_cases x
      · exact hadjPQ a₀ ha₀P₁ b₀ hb₀Q
      · exact (hadjPQ a₁ ha₁P₁ b₀ hb₀Q).symm
      · exact hadjPQ a₁ ha₁P₁ b₁ hb₁Q
      · exact (hadjPQ a₂ ha₂P₁ b₁ hb₁Q).symm
      · exact hadjPQ a₂ ha₂P₁ b₂ hb₂Q
      · exact hadjb23
      · exact (hadjPQ a₀ ha₀P₁ b₃ hb₃Q).symm
    refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hinj⟩⟩
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
    · exact hstep x
    · exact (hstep y).symm

end CycleAvoidanceAndForcing

/-! ### 4. General Multipartite Lower Bounds -/

section MultipartiteLowerBounds

private lemma cliqueUnion_two_ne_bot {n : ℕ} (hn : 1 ≤ n) :
    cliqueUnion (fun _ : Fin n ↦ 2) ≠ ⊥ := by
  intro hbot
  have hadj : (cliqueUnion (fun _ : Fin n ↦ 2)).Adj ⟨⟨0, hn⟩, 0⟩ ⟨⟨0, hn⟩, 1⟩ :=
    cliqueUnion_adj_mk_self.mpr (by decide)
  rw [hbot] at hadj
  exact hadj

/-- When `j ≤ 2` and `1 ≤ n`, `completeEquipartiteGraph j t` is bipartite so no `t` can force
`(n K_2, C_{2m+3})`:
`multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2)) (cycleGraph (2 * m + 3)) = ⊤`. -/
theorem multipartiteRamseyNumber₂_le_two_eq_top_of_odd_cycle {j n m : ℕ} (hj : j ≤ 2) (hn : 1 ≤ n) :
    multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2)) (cycleGraph (2 * m + 3)) = ⊤ := by
  rw [multipartiteRamseyNumber₂_eq_top_iff]
  intro t hram
  have hsub := (isEdgeRamsey₂_completeEquipartiteGraph_iff_subgraph.mp hram) ⊥ bot_le
  rcases hsub with hM | hC
  · exact free_bot (cliqueUnion_two_ne_bot hn) hM
  · have hbip : (completeEquipartiteGraph j t \ ⊥).IsBipartite := by
      have heq : completeEquipartiteGraph j t \ ⊥ = completeEquipartiteGraph j t := sdiff_bot
      rw [heq]
      refine ⟨Coloring.mk (fun v ↦ Fin.castLE hj v.1) fun {u v} huv hEq ↦ ?_⟩
      rw [completeEquipartiteGraph_adj] at huv
      exact huv (Fin.castLE_injective hj hEq)
    exact not_cycleGraph_odd_isContained_of_isBipartite hbip m hC

/-- Bipartite lower bound for `(n K_2, C_{2m+3})`: if `2 ≤ j`, `1 ≤ n`, and
`(j - 1) * t₀ < 2 * n`, then
`(t₀ : ℕ∞) < multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2))`
`(cycleGraph (2 * m + 3))`. -/
theorem coe_lt_multipartiteRamseyNumber₂_bipartite {j n m t₀ : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (hbound : (j - 1) * t₀ < 2 * n) :
    (t₀ : ℕ∞) <
      multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2)) (cycleGraph (2 * m + 3)) := by
  by_cases ht : t₀ = 0
  · subst ht
    refine coe_lt_multipartiteRamseyNumber₂_of_avoid (G := ⊥) bot_le
      (free_bot (cliqueUnion_two_ne_bot hn)) ?_
    rw [sdiff_bot]
    have heq : completeEquipartiteGraph j 0 = ⊥ :=
      completeEquipartiteGraph_eq_bot_iff.mpr (.inr rfl)
    rw [heq]
    exact not_cycleGraph_odd_isContained_of_isBipartite (.bot _) m
  · let i₀ : Fin j := ⟨0, by omega⟩
    let S : Finset (Fin j × Fin t₀) := Finset.univ.filter fun v ↦ v.1 ≠ i₀
    have hS_card : S.card = (j - 1) * t₀ := by
      have hS_eq : S = (Finset.univ.erase i₀) ×ˢ (Finset.univ : Finset (Fin t₀)) := by
        ext ⟨a, b⟩
        simp [S]
      rw [hS_eq, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    let G : SimpleGraph (Fin j × Fin t₀) :=
      { Adj := fun u v ↦ u.1 ≠ v.1 ∧ u.1 ≠ i₀ ∧ v.1 ≠ i₀
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hGK : G ≤ completeEquipartiteGraph j t₀ := fun _ _ h ↦ h.1
    have hnoM : ¬ cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G := by
      refine not_cliqueUnion_two_isContained_of_support_card_lt (S := S) ?_ ?_
      · rw [hS_card]
        exact hbound
      · intro u v huv
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv.2.2⟩⟩
    have hbip : (completeEquipartiteGraph j t₀ \ G).IsBipartite := by
      refine ⟨Coloring.mk (fun v ↦ if v.1 = i₀ then (0 : Fin 2) else 1) fun {u v} huv hEq ↦ ?_⟩
      rw [sdiff_adj, completeEquipartiteGraph_adj] at huv
      rcases huv with ⟨hne, hnotG⟩
      by_cases hu : u.1 = i₀ <;> by_cases hv : v.1 = i₀
      · exact hne (hu.trans hv.symm)
      · simp [hu, hv] at hEq
      · simp [hu, hv] at hEq
      · exact hnotG ⟨hne, hu, hv⟩
    exact coe_lt_multipartiteRamseyNumber₂_of_avoid hGK hnoM
      (not_cycleGraph_odd_isContained_of_isBipartite hbip m)

/-- Three-vertex-cover lower bound for `(n K_2, C_7)`: if `2 ≤ j`, `1 ≤ n`, and
`j * t₀ - 3 < 2 * n`, then
`(t₀ : ℕ∞) < multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2)) (cycleGraph 7)`. -/
theorem coe_lt_multipartiteRamseyNumber₂_three_cover {j n t₀ : ℕ} (hj : 2 ≤ j) (hn : 1 ≤ n)
    (hbound : j * t₀ - 3 < 2 * n) :
    (t₀ : ℕ∞) < multipartiteRamseyNumber₂ j (cliqueUnion (fun _ : Fin n ↦ 2)) (cycleGraph 7) := by
  rcases hj.eq_or_lt with rfl | hj3
  · rw [show (7 : ℕ) = 2 * 2 + 3 by decide,
      multipartiteRamseyNumber₂_le_two_eq_top_of_odd_cycle le_rfl hn]
    exact ENat.natCast_lt_top t₀
  · by_cases ht : t₀ = 0
    · subst ht
      refine coe_lt_multipartiteRamseyNumber₂_of_avoid (G := ⊥) bot_le
        (free_bot (cliqueUnion_two_ne_bot hn)) ?_
      rw [sdiff_bot, completeEquipartiteGraph_eq_bot_iff.mpr (.inr rfl)]
      exact not_cycleGraph_odd_isContained_of_isBipartite (.bot _) 2
    · have h3le : 3 ≤ Fintype.card (Fin j × Fin t₀) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        have ht1 : 1 ≤ t₀ := Nat.one_le_iff_ne_zero.mpr ht
        nlinarith
      obtain ⟨S, -, hScard⟩ :=
        Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin j × Fin t₀))) h3le
      let G : SimpleGraph (Fin j × Fin t₀) :=
        { Adj := fun u v ↦ (completeEquipartiteGraph j t₀).Adj u v ∧ u ∉ S ∧ v ∉ S
          symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
          loopless := ⟨fun _ h ↦ (completeEquipartiteGraph j t₀).loopless.irrefl _ h.1⟩ }
      have hGK : G ≤ completeEquipartiteGraph j t₀ := fun _ _ h ↦ h.1
      have hnoM : ¬ cliqueUnion (fun _ : Fin n ↦ 2) ⊑ G := by
        refine not_cliqueUnion_two_isContained_of_support_card_lt (S := Finset.univ \ S) ?_ ?_
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hScard]
          exact hbound
        · intro u v huv
          exact ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huv.2.1⟩,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, huv.2.2⟩⟩
      have hind : (completeEquipartiteGraph j t₀ \ G).IsIndepSet (Sᶜ : Set (Fin j × Fin t₀)) := by
        intro u hu v hv _ huv
        rw [sdiff_adj] at huv
        exact huv.2 ⟨huv.1, hu, hv⟩
      exact coe_lt_multipartiteRamseyNumber₂_of_avoid hGK hnoM
        (not_cycleGraph_seven_isContained_of_indep_cover (le_of_eq hScard) hind)

end MultipartiteLowerBounds

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness for multipartite Ramsey lower bounds:
1. `m_2(2 K_2, C_7) = ⊤` (two-part equipartite graphs never force `(2 K_2, C_7)`).
2. `(1 : ℕ∞) < m_3(2 K_2, C_7)` via the bipartite lower bound (`(3 - 1) * 1 < 2 * 2`).
3. `(2 : ℕ∞) < m_4(3 K_2, C_7)` via the three-vertex-cover lower bound (`4 * 2 - 3 = 5 < 6`),
   strictly improving on the bipartite threshold (`(4 - 1) * 2 = 6`). -/
private theorem exists_nontrivial_multipartiteRamseyNumber₂_witness :
    Nontrivial (Fin 3) ∧
      multipartiteRamseyNumber₂ 2 (cliqueUnion (fun _ : Fin 2 ↦ 2)) (cycleGraph 7) = ⊤ ∧
      (1 : ℕ∞) < multipartiteRamseyNumber₂ 3 (cliqueUnion (fun _ : Fin 2 ↦ 2)) (cycleGraph 7) ∧
      (2 : ℕ∞) < multipartiteRamseyNumber₂ 4 (cliqueUnion (fun _ : Fin 3 ↦ 2)) (cycleGraph 7) := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simpa only [Nat.reduceMul, Nat.reduceAdd] using
      multipartiteRamseyNumber₂_le_two_eq_top_of_odd_cycle (j := 2) (n := 2) (m := 2)
        le_rfl (by decide)
  · simpa only [Nat.cast_one, Nat.reduceMul, Nat.reduceAdd] using
      coe_lt_multipartiteRamseyNumber₂_bipartite (j := 3) (n := 2) (m := 2) (t₀ := 1)
        (by decide) (by decide) (by decide)
  · exact coe_lt_multipartiteRamseyNumber₂_three_cover (j := 4) (n := 3) (t₀ := 2)
      (by decide) (by decide) (by decide)

/-- Concrete `[Nontrivial]` witness separating `C₇`-forcing and `C₇`-avoidance on `7`-vertex
complete multipartite graphs and demonstrating matching containment:
1. `K_{3,2,2}` contains `cycleGraph 7` (by `cycleGraph_seven_isContained_of_completeMultipartite`).
2. `K_{4,2,1}` avoids `cycleGraph 7` (by `not_cycleGraph_seven_isContained_of_indep_cover`, showing
   sharpness of the maximum-part bound `≤ |R| - 4`).
3. `cycleGraph 7` contains a `3`-edge matching (`cliqueUnion (fun _ : Fin 3 ↦ 2)`) but avoids a
   `4`-edge matching (`cliqueUnion (fun _ : Fin 4 ↦ 2)`). -/
private theorem exists_nontrivial_c7_completeMultipartite_witness :
    Nontrivial (Fin 7) ∧
      (let p322 : Fin 7 → Fin 3 := fun x ↦ if x.1 < 3 then 0 else if x.1 < 5 then 1 else 2
       cycleGraph 7 ⊑ _root_.SimpleGraph.comap p322 ⊤) ∧
      (let p421 : Fin 7 → Fin 3 := fun x ↦ if x.1 < 4 then 0 else if x.1 < 6 then 1 else 2
       ¬ cycleGraph 7 ⊑ _root_.SimpleGraph.comap p421 ⊤) ∧
      cliqueUnion (fun _ : Fin 3 ↦ 2) ⊑ cycleGraph 7 ∧
      ¬ cliqueUnion (fun _ : Fin 4 ↦ 2) ⊑ cycleGraph 7 := by
  let p322 : Fin 7 → Fin 3 := fun x ↦ if x.1 < 3 then 0 else if x.1 < 5 then 1 else 2
  let p421 : Fin 7 → Fin 3 := fun x ↦ if x.1 < 4 then 0 else if x.1 < 6 then 1 else 2
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · refine cycleGraph_seven_isContained_of_completeMultipartite (R := Finset.univ) p322
      (fun u _ v _ hne ↦ by simpa using hne) (by decide) (by decide) ?_
    intro i
    fin_cases i <;> decide
  · refine not_cycleGraph_seven_isContained_of_indep_cover (S := {4, 5, 6}) (by decide) ?_
    intro u hu v hv _ huv
    have hu' : u.1 < 4 := by
      have h0 : u ∉ ({4, 5, 6} : Finset (Fin 7)) := hu
      fin_cases u <;> simp at h0 ⊢
    have hv' : v.1 < 4 := by
      have h0 : v ∉ ({4, 5, 6} : Finset (Fin 7)) := hv
      fin_cases v <;> simp at h0 ⊢
    simp only [comap_adj, top_adj, hu', ↓reduceIte, hv'] at huv
    exact huv rfl
  · let f : Fin 3 → Fin 7
      | 0 => 0
      | 1 => 2
      | 2 => 4
    let g : Fin 3 → Fin 7
      | 0 => 1
      | 1 => 3
      | 2 => 5
    exact cliqueUnion_two_isContained_iff.mpr
      ⟨f, g, by decide, by decide, by decide, by decide⟩
  · refine not_cliqueUnion_two_isContained_of_support_card_lt (S := Finset.univ)
      (by decide) (fun u v _ ↦ ⟨Finset.mem_univ u, Finset.mem_univ v⟩)

end Witnesses

end PaperLib.SimpleGraph
