module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded

import PaperLib.Combinatorics.HereditaryGraph.Cochromatic
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoBiclique
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoCore
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.RadiusTwoTemplate
import PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring

/-!
# Kierstead–Penrice Theorem: $\chi$-Boundedness of Radius-Two Trees

This module proves the **Kierstead–Penrice theorem** (1994) for universal and general radius-two
trees, together with radius-one base cases and sharpness counterexamples:

1. **Base cases and sharpness**:
   - Every finite tree of radius at most $1$ embeds as an induced subgraph into
     `SimpleGraph.optionStarGraph (Nat.card W)` and is therefore $\chi$-bounded
     (`SimpleGraph.isIndContained_optionStarGraph_of_isTree_of_radius_le_one`,
     `SimpleGraph.isChiBoundedFor_of_isTree_of_radius_le_one`).
   - Using the Mycielski construction from
     `PaperLib.Combinatorics.SimpleGraph.Mycielski.Coloring`, dropping acyclicity (`T.IsTree`)
     breaks the theorem even at radius $1$:
     `SimpleGraph.radius_top_fin_three_le_two` yet
     `SimpleGraph.not_isChiBoundedFor_top_fin_three`.
   - For $T_{2,1} \cong P_5$, `cycleGraph 5` is induced-$T_{2,1}$-free and triangle-free yet
     not $2$-colorable, refuting the identity binding function
     (`SimpleGraph.isInducedSubgraphFree_radiusTwoTree_two_one_cycleGraph_five`,
     `SimpleGraph.not_isChiBoundedForWith_radiusTwoTree_two_one_id`).
2. **Kierstead–Penrice theorem and corollaries**:
   - `SimpleGraph.isChiBoundedFor_radiusTwoTree`: every universal radius-two tree $T_{d, k}$
     defines a $\chi$-bounded hereditary class (proved by induction on complete equipartite
     subgraph exclusion via `RadiusTwoBiclique` and `RadiusTwoTemplate`).
   - `SimpleGraph.isChiBoundedFor_of_isTree_of_radius_le_two`: every finite tree of radius at
     most $2$ defines a $\chi$-bounded hereditary class (via the universal embedding in
     `PaperLib.Combinatorics.HereditaryGraph.ChiBounded`).
   - `SimpleGraph.exists_monotone_chiBound_radiusTwoTree`,
     `SimpleGraph.exists_monotone_chiBound_of_isTree_of_radius_le_two`: monotone $\chi$-binding
     functions for universal and general radius-two trees.

## Main results

- `SimpleGraph.isIndContained_optionStarGraph_of_isTree_of_radius_le_one`,
  `SimpleGraph.isChiBoundedFor_of_isTree_of_radius_le_one`
- `SimpleGraph.radius_top_fin_three_le_two`,
  `SimpleGraph.not_isChiBoundedFor_top_fin_three`
- `SimpleGraph.isInducedSubgraphFree_radiusTwoTree_two_one_cycleGraph_five`,
  `SimpleGraph.not_isChiBoundedForWith_radiusTwoTree_two_one_id`
- `SimpleGraph.isChiBoundedFor_radiusTwoTree`
- `SimpleGraph.isChiBoundedFor_of_isTree_of_radius_le_two`,
  `SimpleGraph.exists_monotone_chiBound_radiusTwoTree`,
  `SimpleGraph.exists_monotone_chiBound_of_isTree_of_radius_le_two`

## References

- H. A. Kierstead and S. G. Penrice, *Radius two trees specify $\chi$-bounded classes*,
  J. Combin. Theory Ser. B **60** (1994), 305–325.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*,
  J. Graph Theory **95** (2020), 473–504.
-/

public section

namespace SimpleGraph

/-! ### 1. Base Cases and Sharpness -/

section BaseCasesAndSharpness

/-- Every finite tree `T` of radius at most `1` embeds as an induced subgraph into the star
`optionStarGraph (Nat.card W)`. -/
theorem isIndContained_optionStarGraph_of_isTree_of_radius_le_one {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hr : T.radius ≤ 1) :
    T ⊴ optionStarGraph (Nat.card W) := by
  classical
  have : Nonempty W := hT.connected.nonempty
  obtain ⟨r, hr_eq⟩ := T.exists_eccent_eq_radius
  have hdist : ∀ v : W, T.edist r v ≤ 1 :=
    fun v ↦ T.edist_le_eccent.trans (hr_eq.trans_le hr)
  have hadj : ∀ v : W, v ≠ r → T.Adj r v := fun v hv ↦
    (edist_le_one_iff_adj_or_eq.mp (hdist v)).resolve_right hv.symm
  let e : W ≃ Fin (Nat.card W) := Finite.equivFin W
  let f : W → Option (Fin (Nat.card W)) := fun v ↦ if v = r then none else some (e v)
  have hf_inj : Function.Injective f := by
    intro u v heq
    by_cases hu : u = r <;> by_cases hv : v = r
    · exact hu.trans hv.symm
    · simp [f, hu, hv] at heq
    · simp [f, hu, hv] at heq
    · simp only [f, hu, hv, ↓reduceIte, Option.some.injEq] at heq
      exact e.injective heq
  refine ⟨⟨⟨f, hf_inj⟩, fun {u v} ↦ ?_⟩⟩
  change (optionStarGraph (Nat.card W)).Adj (f u) (f v) ↔ T.Adj u v
  by_cases hu : u = r <;> by_cases hv : v = r
  · rw [hu, hv]; exact iff_of_false (SimpleGraph.irrefl _) (SimpleGraph.irrefl _)
  · rw [hu]
    simp only [f, ↓reduceIte, hv, optionStarGraph_adj_none_some, true_iff]
    exact hadj v hv
  · rw [hv]
    simp only [f, hu, ↓reduceIte, optionStarGraph_adj_some_none, true_iff]
    exact (hadj u hu).symm
  · simp only [f, hu, hv, ↓reduceIte, not_optionStarGraph_adj_some_some, false_iff]
    intro huv
    have hp1 : (Walk.cons (hadj u hu) (Walk.cons huv Walk.nil)).IsPath := by
      rw [Walk.isPath_def]
      simp [(hadj u hu).ne, huv.ne, (hadj v hv).ne]
    have hp2 : (Walk.cons (hadj v hv) Walk.nil).IsPath := by
      rw [Walk.isPath_def]
      simp [(hadj v hv).ne]
    have hlen := congrArg (fun p : T.Path r v ↦ p.1.length)
      ((hT.isAcyclic.subsingleton_path r v).elim ⟨_, hp1⟩ ⟨_, hp2⟩)
    simp at hlen

/-- Every finite tree `T` of radius at most `1` defines a $\chi$-bounded hereditary class. -/
theorem isChiBoundedFor_of_isTree_of_radius_le_one {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hr : T.radius ≤ 1) : T.IsChiBoundedFor :=
  (isChiBoundedFor_optionStarGraph (Nat.card W)).mono_left
    (isIndContained_optionStarGraph_of_isTree_of_radius_le_one hT hr)

/-- The triangle `⊤ : SimpleGraph (Fin 3)` has radius at most `2` (in fact `1`). -/
theorem radius_top_fin_three_le_two : (⊤ : SimpleGraph (Fin 3)).radius ≤ 2 := by
  refine radius_le_eccent (u := (0 : Fin 3)) |>.trans (eccent_le_iff _ _ |>.mpr fun v ↦ ?_)
  fin_cases v
  · simp
  · exact (edist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)).trans_le
      one_le_two
  · exact (edist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)).trans_le
      one_le_two

/-- Dropping the tree (`T.IsTree`) hypothesis from the Kierstead–Penrice theorem fails even for
connected graphs of radius at most `2`: `K_3`-free graphs have unbounded chromatic number via
Mycielski graphs. -/
theorem not_isChiBoundedFor_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsChiBoundedFor := by
  rintro ⟨f, hf⟩
  let k : ℕ := max (f 0) (max (f 1) (f 2))
  obtain ⟨n, G, hcf, hχ⟩ :=
    PaperLib.SimpleGraph.exists_cliqueFree_three_chromaticNumber_eq (k + 2)
  have hfree : G.IsInducedSubgraphFree (⊤ : SimpleGraph (Fin 3)) :=
    (isInducedSubgraphFree_top_iff_cliqueFree G 3).mpr hcf
  have hω : G.cliqueNum ≤ 2 := by
    by_contra hgt
    obtain ⟨s, hs⟩ := exists_isNClique_cliqueNum (G := G)
    have h3 : 3 ≤ s.card := by rw [hs.2]; omega
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h3
    exact hcf t ⟨fun _ hx _ hy hne ↦ hs.1 (hts hx) (hts hy) hne, ht⟩
  have hfk : f G.cliqueNum ≤ k + 1 := by
    have : G.cliqueNum = 0 ∨ G.cliqueNum = 1 ∨ G.cliqueNum = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> omega
  have hcol : G.Colorable (k + 1) := (hf.colorable hfree).mono hfk
  have hle : G.chromaticNumber ≤ (k + 1 : ℕ) := chromaticNumber_le_iff_colorable.mpr hcol
  rw [hχ] at hle
  norm_cast at hle
  omega

/-- `cycleGraph 5` is induced-`radiusTwoTree 2 1`-free (i.e., $P_5$-free). -/
theorem isInducedSubgraphFree_radiusTwoTree_two_one_cycleGraph_five :
    (cycleGraph 5).IsInducedSubgraphFree (radiusTwoTree 2 1) := by
  rintro ⟨f⟩
  have hC5 : ∀ x a b : Fin 5,
      a ≠ x → ¬ (cycleGraph 5).Adj x a →
      b ≠ x → ¬ (cycleGraph 5).Adj x b →
      a ≠ b → (cycleGraph 5).Adj a b := by decide
  have hadj := hC5 (f none) (f (some (0, some 0))) (f (some (1, some 0)))
    (f.injective.ne (by simp))
    (fun h ↦ not_radiusTwoTree_adj_none_some_some 2 1 0 0 (f.map_rel_iff'.mp h))
    (f.injective.ne (by simp))
    (fun h ↦ not_radiusTwoTree_adj_none_some_some 2 1 1 0 (f.map_rel_iff'.mp h))
    (f.injective.ne (by simp))
  have hadj' := f.map_rel_iff'.mp hadj
  simp [radiusTwoTree_adj_some_iff, starForest_adj] at hadj'

/-- The graph `cycleGraph 5` is induced-`radiusTwoTree 2 1`-free and triangle-free
(`ω(C_5) ≤ 2`), yet not `2`-colorable, so the identity function `id` is not a $\chi$-binding
function for `radiusTwoTree 2 1`. -/
theorem not_isChiBoundedForWith_radiusTwoTree_two_one_id :
    ¬ (radiusTwoTree 2 1).IsChiBoundedForWith id := by
  intro h
  have hcol := h.colorable isInducedSubgraphFree_radiusTwoTree_two_one_cycleGraph_five
  have hcf : (cycleGraph 5).CliqueFree 3 := by
    intro s hs
    have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
        (cycleGraph 5).Adj a b → (cycleGraph 5).Adj a c → ¬ (cycleGraph 5).Adj b c := by decide
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq (by rw [hs.2] : 3 ≤ s.card)
    rcases Finset.card_eq_three.mp ht3 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    exact htri a b c hab hac hbc
      (hs.1 (hts (by simp)) (hts (by simp)) hab)
      (hs.1 (hts (by simp)) (hts (by simp)) hac)
      (hs.1 (hts (by simp)) (hts (by simp)) hbc)
  have hω : (cycleGraph 5).cliqueNum ≤ 2 := by
    by_contra hgt
    obtain ⟨s, hs⟩ := exists_isNClique_cliqueNum (G := cycleGraph 5)
    have h3 : 3 ≤ s.card := by rw [hs.2]; omega
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h3
    exact hcf t ⟨fun _ hx _ hy hne ↦ hs.1 (hts hx) (hts hy) hne, ht⟩
  have h2 : (cycleGraph 5).Colorable 2 := hcol.mono hω
  rcases h2 with ⟨c⟩
  have hn : ∀ c0 c1 c2 c3 c4 : Fin 2,
      c0 = c1 ∨ c1 = c2 ∨ c2 = c3 ∨ c3 = c4 ∨ c4 = c0 := by decide
  rcases hn (c 0) (c 1) (c 2) (c 3) (c 4) with h01 | h12 | h23 | h34 | h40
  · exact c.valid (by decide : (cycleGraph 5).Adj 0 1) h01
  · exact c.valid (by decide : (cycleGraph 5).Adj 1 2) h12
  · exact c.valid (by decide : (cycleGraph 5).Adj 2 3) h23
  · exact c.valid (by decide : (cycleGraph 5).Adj 3 4) h34
  · exact c.valid (by decide : (cycleGraph 5).Adj 4 0) h40

end BaseCasesAndSharpness

/-! ### 2. Kierstead–Penrice Theorem and Corollaries -/

section KiersteadPenrice

open PaperLib.SimpleGraph

private theorem exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph
    (s : ℕ) (hs : 2 ≤ s) :
    ∀ p : ℕ, 1 ≤ p → ∀ t : ℕ, 1 ≤ t →
      ∃ C : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree (radiusTwoTree s s) →
        ¬ (completeEquipartiteGraph p t ⊑ G) → G.Colorable C := by
  intro p
  induction p with
  | zero => intro hp; omega
  | succ p ih =>
    cases p with
    | zero =>
      intro _ t _
      refine ⟨t, fun {V} _ G _ hnot ↦ ?_⟩
      have : Fintype V := Fintype.ofFinite V
      have hlt : Fintype.card V < t := by
        by_contra hge
        push Not at hge
        have hle : Fintype.card (Fin 1 × Fin t) ≤ Fintype.card V := by simpa using hge
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
        apply hnot
        refine ⟨⟨⟨emb, fun {u v} huv ↦ ?_⟩, emb.injective⟩⟩
        rw [completeEquipartiteGraph_adj] at huv
        exact (huv (Fin.ext (by omega))).elim
      exact G.colorable_of_fintype.mono hlt.le
    | succ p =>
      cases p with
      | zero =>
        intro _ t ht
        obtain ⟨C, hC⟩ :=
          exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_two s t ht
        exact ⟨C, fun G hfree hnot ↦ hC G hfree hnot⟩
      | succ p =>
        intro _ t ht
        exact exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph_succ.{0, 0}
          (p := p + 2) (by omega) hs (ih (by omega)) t ht

/-- **Kierstead–Penrice theorem** (1994, universal radius-two trees): for every `d, k : ℕ`,
the class of finite induced-`radiusTwoTree d k`-free simple graphs is $\chi$-bounded. -/
theorem isChiBoundedFor_radiusTwoTree (d k : ℕ) : (radiusTwoTree d k).IsChiBoundedFor := by
  let s : ℕ := max (max d k) 2
  have hs : 2 ≤ s := le_max_right _ _
  have hd : d ≤ s := (le_max_left d k).trans (le_max_left _ _)
  have hk : k ≤ s := (le_max_right d k).trans (le_max_left _ _)
  refine IsChiBoundedFor.mono_left ?_ (radiusTwoTree_isIndContained_of_le hd hk)
  let bound : ℕ → ℕ := fun ω ↦
    (exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph s hs
      (ω + 1) (Nat.succ_pos ω) 1 le_rfl).choose
  refine ⟨bound, IsChiBoundedForWith.of_forall_cliqueFree_colorable fun V _ G ω hfree hcf ↦ ?_⟩
  refine (exists_colorable_of_radiusTwoTree_free_of_not_completeEquipartiteGraph s hs
      (ω + 1) (Nat.succ_pos ω) 1 le_rfl).choose_spec G hfree ?_
  rintro ⟨φ⟩
  classical
  let f : Fin (ω + 1) → V := fun i ↦ φ (i, 0)
  have hf_inj : Function.Injective f := fun i j hij ↦
    congrArg Prod.fst (φ.injective hij)
  let S : Finset V := Finset.univ.image f
  have hS_card : S.card = ω + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hS_clique : G.IsClique (S : Set V) := by
    intro u hu v hv huv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h ↦ huv (congrArg f h)
    exact φ.toHom.map_rel (completeEquipartiteGraph_adj.mpr hij)
  exact hcf S ⟨hS_clique, hS_card⟩

/-- **Kierstead–Penrice theorem (arbitrary finite trees of radius at most `2`)**: every finite tree
`T` on `W` of radius at most `2` defines a $\chi$-bounded hereditary class. -/
theorem isChiBoundedFor_of_isTree_of_radius_le_two {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) (hr : T.radius ≤ 2) : T.IsChiBoundedFor :=
  (isChiBoundedFor_radiusTwoTree (Nat.card W) (Nat.card W)).mono_left
    (isIndContained_radiusTwoTree_of_isTree_of_radius_le_two hT hr)

/-- Every universal radius-two tree `radiusTwoTree d k` admits a monotone $\chi$-binding
function. -/
theorem exists_monotone_chiBound_radiusTwoTree (d k : ℕ) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (radiusTwoTree d k).IsChiBoundedForWith f :=
  (isChiBoundedFor_radiusTwoTree d k).exists_monotone_chiBound

/-- Every finite tree `T` on `W` of radius at most `2` admits a monotone $\chi$-binding
function. -/
theorem exists_monotone_chiBound_of_isTree_of_radius_le_two {W : Type*} [Finite W]
    {T : SimpleGraph W} (hT : T.IsTree) (hr : T.radius ≤ 2) :
    ∃ f : ℕ → ℕ, Monotone f ∧ T.IsChiBoundedForWith f :=
  (isChiBoundedFor_of_isTree_of_radius_le_two hT hr).exists_monotone_chiBound

end KiersteadPenrice

end SimpleGraph
