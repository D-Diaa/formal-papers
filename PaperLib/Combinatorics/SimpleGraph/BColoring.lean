module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.IntervalCases

/-!
# $b$-Colorings and the $b$-Chromatic Number of Simple Graphs

This module develops the general theory of $b$-colorings and the $b$-chromatic number
$\varphi(G)$ of a simple graph $G$ (Irving and Manlove 1999; Kouider and Mah\'eo 2002):

1. **$b$-colorings and $b$-vertices**:
   `SimpleGraph.Coloring.IsBColoring` defines a proper vertex coloring $c : V \to \alpha$ in
   which every color $i \in \alpha$ has at least one $b$-vertex $x \in V$ with $c(x) = i$ that
   is adjacent to a vertex of every other color $j \ne i$. We establish isomorphism/recoloring
   invariance (`isBColoring_coloringCongr_iff`), color-count bounds (`card_le`,
   `card_le_degree_add_one`, `card_le_maxDegree_add_one`), and the degree-count bound
   `card_le_card_degree_ge` showing $|\alpha| \le |\{v \in V \mid |\alpha| - 1 \le \deg_G(v)\}|$.
2. **$b$-chromatic number $\varphi(G)$**:
   `SimpleGraph.bChromaticNumber` defines $\varphi(G) = \sup \{k \in \mathbb{N} \mid G \text{ admits
   a } b\text{-coloring with } k \text{ colors}\}$. We prove existence of an optimal
   $b$-coloring, upper bounds from vertex count, maximum degree $\Delta(G) + 1$, and vertex
   degree counts, and invariance under graph isomorphism (`Iso.bChromaticNumber_eq`).
3. **Exact values on classical graph families**:
   - edgeless graphs: $\varphi(\bot) = 1$ for nonempty finite graphs (`bChromaticNumber_bot`),
   - complete graphs: $\varphi(K_n) = n$ (`bChromaticNumber_completeGraph`),
   - paths: $\varphi(P_2) = \varphi(P_3) = \varphi(P_4) = 2$ and $\varphi(P_n) = 3$ for all
     $n \ge 5$ (`bChromaticNumber_pathGraph`),
   - cycles: $\varphi(C_3) = 3$, $\varphi(C_4) = 2$, and $\varphi(C_n) = 3$ for all $n \ge 5$
     (`bChromaticNumber_cycleGraph`),
   - complete bipartite graphs: $\varphi(K_{m, n}) = 2$ for nonempty finite parts
     (`bChromaticNumber_completeBipartiteGraph`).

## Main declarations

* **Predicate and bounds**: `SimpleGraph.Coloring.IsBColoring`,
  `SimpleGraph.Coloring.isBColoring_def`, `SimpleGraph.Coloring.isBColoring_iff`,
  `SimpleGraph.Coloring.isBColoring_coloringCongr_iff`,
  `SimpleGraph.Coloring.IsBColoring.card_le`,
  `SimpleGraph.Coloring.IsBColoring.card_le_degree_add_one`,
  `SimpleGraph.Coloring.IsBColoring.card_le_maxDegree_add_one`,
  `SimpleGraph.Coloring.IsBColoring.card_le_card_degree_ge`.
* **$b$-chromatic number**: `SimpleGraph.bChromaticNumber`,
  `SimpleGraph.bChromaticNumber_def`, `SimpleGraph.bChromaticNumber_le_card`,
  `SimpleGraph.one_le_bChromaticNumber`, `SimpleGraph.exists_isBColoring_bChromaticNumber`,
  `SimpleGraph.le_bChromaticNumber`, `SimpleGraph.bChromaticNumber_le_maxDegree_add_one`,
  `SimpleGraph.Iso.bChromaticNumber_eq`.
* **Classical graph families**: `SimpleGraph.bChromaticNumber_bot`,
  `SimpleGraph.bChromaticNumber_completeGraph`, `SimpleGraph.bChromaticNumber_pathGraph`,
  `SimpleGraph.bChromaticNumber_cycleGraph`, `SimpleGraph.bChromaticNumber_completeBipartiteGraph`.
-/

public section

open Finset Function

namespace SimpleGraph

section Definitions
variable {V : Type*} {G : SimpleGraph V} {α : Type*}

/-- A proper vertex coloring `c : G.Coloring α` is a *$b$-coloring* if every color `i : α` has
at least one *$b$-vertex* `x : V` with `c x = i` adjacent to a vertex of every other color
`j ≠ i`. -/
@[expose] def Coloring.IsBColoring (c : G.Coloring α) : Prop :=
  ∀ i : α, ∃ x : V, c x = i ∧ ∀ j : α, j ≠ i → ∃ y : V, c y = j ∧ G.Adj x y

/-- Definitional unfolding of `SimpleGraph.Coloring.IsBColoring`. -/
lemma Coloring.isBColoring_def (c : G.Coloring α) :
    c.IsBColoring =
      ∀ i : α, ∃ x : V, c x = i ∧ ∀ j : α, j ≠ i → ∃ y : V, c y = j ∧ G.Adj x y := rfl

/-- Characterization of `SimpleGraph.Coloring.IsBColoring`. -/
theorem Coloring.isBColoring_iff {c : G.Coloring α} :
    c.IsBColoring ↔
      ∀ i : α, ∃ x : V, c x = i ∧ ∀ j : α, j ≠ i → ∃ y : V, c y = j ∧ G.Adj x y := .rfl

/-- The *$b$-chromatic number* $\varphi(G)$ of a simple graph `G`, defined as the supremum of
all `k : ℕ` for which `G` admits a $b$-coloring with `Fin k` colors. -/
@[expose] noncomputable def bChromaticNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ c : G.Coloring (Fin k), c.IsBColoring}

/-- Definitional unfolding of `SimpleGraph.bChromaticNumber`. -/
lemma bChromaticNumber_def (G : SimpleGraph V) :
    G.bChromaticNumber = sSup {k : ℕ | ∃ c : G.Coloring (Fin k), c.IsBColoring} := rfl

end Definitions

section BasicBounds
variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Transport of $b$-colorings along graph isomorphisms and color equivalences. -/
theorem Coloring.isBColoring_coloringCongr_iff (f : G ≃g H) (g : α ≃ β) (c : G.Coloring α) :
    (coloringCongr f g c).IsBColoring ↔ c.IsBColoring := by
  constructor
  · intro h i
    obtain ⟨y, hy, hadj⟩ := h (g i)
    dsimp [coloringCongr] at hy
    refine ⟨f.symm y, g.injective hy, fun j hji ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := hadj (g j) (g.injective.ne hji)
    dsimp [coloringCongr] at hz
    exact ⟨f.symm z, g.injective hz, f.symm.map_rel_iff.mpr hyz⟩
  · intro h b
    obtain ⟨x, hx, hadj⟩ := h (g.symm b)
    refine ⟨f x, ?_, fun b' hb' ↦ ?_⟩
    · dsimp [coloringCongr]
      simp [Iso.completeGraph, hx]
    · obtain ⟨y, hy, hxy⟩ := hadj (g.symm b') (g.symm.injective.ne hb')
      refine ⟨f y, ?_, f.map_rel_iff.mpr hxy⟩
      dsimp [coloringCongr]
      simp [Iso.completeGraph, hy]

/-- The number of colors in a $b$-coloring of a finite graph cannot exceed the number of
vertices. -/
theorem Coloring.IsBColoring.card_le [Fintype V] [Fintype α] {c : G.Coloring α}
    (hc : c.IsBColoring) : Fintype.card α ≤ Fintype.card V := by
  choose f hf _ using hc
  have hinj : Injective f := fun i j hij ↦ by rw [← hf i, ← hf j, hij]
  exact Fintype.card_le_of_injective f hinj

/-- A $b$-vertex of a $b$-coloring with finite color type `α` has degree at least
`Fintype.card α - 1`. -/
theorem Coloring.IsBColoring.card_le_degree_add_one [Fintype α] [DecidableRel G.Adj]
    [Fintype V] {c : G.Coloring α} {i : α} {x : V}
    (hadj : ∀ j : α, j ≠ i → ∃ y : V, c y = j ∧ G.Adj x y) :
    Fintype.card α ≤ G.degree x + 1 := by
  classical
  have hsub : Finset.univ.erase i ⊆ (G.neighborFinset x).image c := by
    intro j hj
    rw [mem_erase] at hj
    obtain ⟨y, hy, hxy⟩ := hadj j hj.1
    rw [mem_image]
    exact ⟨y, (mem_neighborFinset G x y).mpr hxy, hy⟩
  have hcard := Finset.card_le_card hsub
  rw [card_erase_of_mem (mem_univ i), card_univ] at hcard
  have himg : ((G.neighborFinset x).image c).card ≤ G.degree x :=
    (Finset.card_image_le).trans (by rw [card_neighborFinset_eq_degree])
  omega

/-- The number of colors in any $b$-coloring is at most `G.maxDegree + 1`. -/
theorem Coloring.IsBColoring.card_le_maxDegree_add_one [Fintype V] [Fintype α] [DecidableRel G.Adj]
    {c : G.Coloring α} (hc : c.IsBColoring) :
    Fintype.card α ≤ G.maxDegree + 1 := by
  rcases isEmpty_or_nonempty α with hemp | ⟨⟨i⟩⟩
  · simp
  · obtain ⟨x, _, hadj⟩ := hc i
    have h1 := Coloring.IsBColoring.card_le_degree_add_one hadj
    have h2 : G.degree x ≤ G.maxDegree := G.degree_le_maxDegree x
    omega

/-- In any $b$-coloring with `k` colors, at least `k` vertices have degree at least `k - 1`. -/
theorem Coloring.IsBColoring.card_le_card_degree_ge [Fintype V] [Fintype α] [DecidableRel G.Adj]
    {c : G.Coloring α} (hc : c.IsBColoring) :
    Fintype.card α ≤ (Finset.univ.filter fun v : V ↦ Fintype.card α - 1 ≤ G.degree v).card := by
  classical
  choose f hf hadj using hc
  have hinj : Injective f := fun i j hij ↦ by rw [← hf i, ← hf j, hij]
  have hsub : Finset.univ.image f ⊆
      Finset.univ.filter (fun v : V ↦ Fintype.card α - 1 ≤ G.degree v) := by
    intro v hv
    rw [mem_image] at hv
    obtain ⟨i, _, rfl⟩ := hv
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hdeg := Coloring.IsBColoring.card_le_degree_add_one (hadj i)
    omega
  calc
    Fintype.card α = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Finset.univ.filter fun v : V ↦ Fintype.card α - 1 ≤ G.degree v).card :=
      Finset.card_le_card hsub

/-- Upper bound `G.bChromaticNumber ≤ Fintype.card V` on finite vertex sets. -/
theorem bChromaticNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.bChromaticNumber ≤ Fintype.card V := by
  rw [bChromaticNumber_def]
  apply csSup_le'
  rintro k ⟨c, hc⟩
  simpa using hc.card_le

private lemma exists_isBColoring_of_coloring [Nonempty V] {G : SimpleGraph V} :
    ∀ {k : ℕ}, 1 ≤ k → G.Coloring (Fin k) → ∃ m : ℕ, 1 ≤ m ∧ ∃ c : G.Coloring (Fin m), c.IsBColoring
  | 0, hk, _ => by omega
  | k + 1, _, c => by
    classical
    by_cases hbc : c.IsBColoring
    · exact ⟨k + 1, by omega, c, hbc⟩
    · simp only [Coloring.isBColoring_iff, not_forall, not_exists, not_and] at hbc
      obtain ⟨i, hi⟩ := hbc
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hne
        · obtain ⟨x⟩ := ‹Nonempty V›
          have hcx : c x = i := by
            generalize c x = a at *
            fin_cases a; fin_cases i; rfl
          obtain ⟨j, hj, _⟩ := hi x hcx
          fin_cases i; fin_cases j; exact absurd rfl hj
        · omega
      have hrecol : ∀ x : V, c x = i → ∃ j : Fin (k + 1), j ≠ i ∧ ∀ y : V, G.Adj x y → c y ≠ j := by
        intro x hxi
        obtain ⟨j, hji, hno⟩ := hi x hxi
        refine ⟨j, hji, fun y hxy hcy ↦ hno y hcy hxy⟩
      choose f hf_ne hf_adj using hrecol
      let g : V → Fin (k + 1) := fun x ↦ if hx : c x = i then f x hx else c x
      have hg_ne_i : ∀ x : V, g x ≠ i := by
        intro x
        dsimp [g]
        split_ifs with hx
        · exact hf_ne x hx
        · exact hx
      have hg_valid : ∀ {x y : V}, G.Adj x y → g x ≠ g y := by
        intro x y hxy
        dsimp [g]
        split_ifs with hx hy hy
        · exact absurd (hx.trans hy.symm) (c.valid hxy)
        · exact fun heq ↦ hf_adj x hx y hxy heq.symm
        · exact fun heq ↦ hf_adj y hy x hxy.symm heq
        · exact c.valid hxy
      let shrink : Fin (k + 1) → Fin k := fun j ↦
        if hj : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
      have hshrink_inj : ∀ {a b : Fin (k + 1)}, a ≠ i → b ≠ i → shrink a = shrink b → a = b := by
        intro a b hai hbi heq
        have ha_ne : a.val ≠ i.val := Fin.val_ne_of_ne hai
        have hb_ne : b.val ≠ i.val := Fin.val_ne_of_ne hbi
        have hval := congrArg Fin.val heq
        simp only [shrink] at hval
        split_ifs at hval <;> simp only at hval <;> ext <;> omega
      let c' : G.Coloring (Fin k) :=
        Coloring.mk (fun x ↦ shrink (g x)) (by
          intro x y hxy heq
          exact hg_valid hxy (hshrink_inj (hg_ne_i x) (hg_ne_i y) heq))
      exact exists_isBColoring_of_coloring hk1 c'

/-- Every nonempty finite graph admits a $1$-color or larger $b$-coloring, so
`1 ≤ G.bChromaticNumber`. -/
theorem one_le_bChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.bChromaticNumber := by
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let c0 : G.Coloring (Fin (Fintype.card V)) :=
    Coloring.mk e (fun h ↦ e.injective.ne (G.ne_of_adj h))
  obtain ⟨m, hm, c, hc⟩ := exists_isBColoring_of_coloring Fintype.card_pos c0
  rw [bChromaticNumber_def]
  exact hm.trans (le_csSup ⟨Fintype.card V, fun r ⟨_, hr⟩ ↦ by simpa using hr.card_le⟩ ⟨c, hc⟩)

/-- A nonempty finite graph admits a $b$-coloring achieving `G.bChromaticNumber` colors. -/
theorem exists_isBColoring_bChromaticNumber [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ c : G.Coloring (Fin G.bChromaticNumber), c.IsBColoring := by
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  let c0 : G.Coloring (Fin (Fintype.card V)) :=
    Coloring.mk e (fun h ↦ e.injective.ne (G.ne_of_adj h))
  obtain ⟨m, _, c, hc⟩ := exists_isBColoring_of_coloring Fintype.card_pos c0
  have hne : {k : ℕ | ∃ c : G.Coloring (Fin k), c.IsBColoring}.Nonempty := ⟨m, c, hc⟩
  have hbdd : BddAbove {k : ℕ | ∃ c : G.Coloring (Fin k), c.IsBColoring} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨c', hc'⟩
    simpa using hc'.card_le
  exact Nat.sSup_mem hne hbdd

/-- Lower bound: if `G` admits a $b$-coloring with `Fin k` colors, then `k ≤ G.bChromaticNumber`. -/
theorem le_bChromaticNumber [Finite V] {k : ℕ} (c : G.Coloring (Fin k)) (hc : c.IsBColoring) :
    k ≤ G.bChromaticNumber := by
  have := Fintype.ofFinite V
  rw [bChromaticNumber_def]
  refine le_csSup ⟨Fintype.card V, ?_⟩ ⟨c, hc⟩
  rintro m ⟨c', hc'⟩
  simpa using hc'.card_le

/-- Upper bound: if no $b$-coloring exists for `k > b`, then `G.bChromaticNumber ≤ b`. -/
theorem bChromaticNumber_le_of_forall_not_isBColoring {b : ℕ}
    (h : ∀ k : ℕ, b < k → ∀ c : G.Coloring (Fin k), ¬ c.IsBColoring) :
    G.bChromaticNumber ≤ b := by
  rw [bChromaticNumber_def]
  apply csSup_le'
  rintro k ⟨c, hc⟩
  by_contra hlt
  exact h k (Nat.not_le.mp hlt) c hc

/-- Maximum-degree upper bound $\varphi(G) \le \Delta(G) + 1$. -/
theorem bChromaticNumber_le_maxDegree_add_one (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.bChromaticNumber ≤ G.maxDegree + 1 := by
  rw [bChromaticNumber_def]
  apply csSup_le'
  rintro k ⟨c, hc⟩
  simpa using hc.card_le_maxDegree_add_one

/-- Graph isomorphisms preserve the $b$-chromatic number. -/
theorem Iso.bChromaticNumber_eq (f : G ≃g H) :
    G.bChromaticNumber = H.bChromaticNumber := by
  have hset :
      {k : ℕ | ∃ c : G.Coloring (Fin k), c.IsBColoring} =
        {k : ℕ | ∃ c : H.Coloring (Fin k), c.IsBColoring} := by
    ext k
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨coloringCongr f (Equiv.refl _) c,
        (Coloring.isBColoring_coloringCongr_iff f (Equiv.refl _) c).mpr hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨coloringCongr f.symm (Equiv.refl _) c,
        (Coloring.isBColoring_coloringCongr_iff f.symm (Equiv.refl _) c).mpr hc⟩
  rw [bChromaticNumber_def, bChromaticNumber_def, hset]

end BasicBounds

section ClassicalGraphs

/-- The $b$-chromatic number of an edgeless nonempty finite graph is `1`. -/
theorem bChromaticNumber_bot (V : Type*) [Finite V] [Nonempty V] :
    (⊥ : SimpleGraph V).bChromaticNumber = 1 := by
  have := Fintype.ofFinite V
  apply le_antisymm
  · have h := (⊥ : SimpleGraph V).bChromaticNumber_le_maxDegree_add_one
    simpa using h
  · exact (⊥ : SimpleGraph V).one_le_bChromaticNumber

/-- The $b$-chromatic number of the complete graph `completeGraph V` is `Fintype.card V`. -/
theorem bChromaticNumber_completeGraph (V : Type*) [Fintype V] :
    (completeGraph V).bChromaticNumber = Fintype.card V := by
  apply le_antisymm ((completeGraph V).bChromaticNumber_le_card)
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let c : (completeGraph V).Coloring (Fin (Fintype.card V)) :=
    Coloring.mk e (fun h ↦ e.injective.ne h)
  refine le_bChromaticNumber c fun i ↦ ?_
  refine ⟨e.symm i, e.apply_symm_apply i, fun j hji ↦ ?_⟩
  refine ⟨e.symm j, e.apply_symm_apply j, ?_⟩
  simp only [completeGraph_eq_top, top_adj]
  exact e.symm.injective.ne hji.symm

private def pathFivePlusColor (n : ℕ) (x : Fin n) : Fin 3 :=
  if x.val = 0 then 1
  else if x.val = 1 then 0
  else if x.val = 2 then 2
  else if x.val = 3 then 1
  else ⟨(x.val - 4) % 2, by omega⟩

private lemma pathFivePlusColor_valid {n : ℕ} {u v : Fin n}
    (hadj : (pathGraph n).Adj u v) : pathFivePlusColor n u ≠ pathFivePlusColor n v := by
  rw [pathGraph_adj] at hadj
  rcases hadj with h | h
  · unfold pathFivePlusColor
    rcases eq_or_ne u.val 0 with hu0 | hu0
    · have hv1 : v.val = 1 := by omega
      simp [hu0, hv1]
    · rcases eq_or_ne u.val 1 with hu1 | hu1
      · have hv2 : v.val = 2 := by omega
        simp [hu1, hv2]
      · rcases eq_or_ne u.val 2 with hu2 | hu2
        · have hv3 : v.val = 3 := by omega
          simp [hu2, hv3]
        · rcases eq_or_ne u.val 3 with hu3 | hu3
          · have hv4 : v.val = 4 := by omega
            simp [hu3, hv4]
          · have hv0 : v.val ≠ 0 := by omega
            have hv1 : v.val ≠ 1 := by omega
            have hv2 : v.val ≠ 2 := by omega
            have hv3 : v.val ≠ 3 := by omega
            simp only [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3, ↓reduceIte, ne_eq]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            omega
  · unfold pathFivePlusColor
    rcases eq_or_ne v.val 0 with hv0 | hv0
    · have hu1 : u.val = 1 := by omega
      simp [hv0, hu1]
    · rcases eq_or_ne v.val 1 with hv1 | hv1
      · have hu2 : u.val = 2 := by omega
        simp [hv1, hu2]
      · rcases eq_or_ne v.val 2 with hv2 | hv2
        · have hu3 : u.val = 3 := by omega
          simp [hv2, hu3]
        · rcases eq_or_ne v.val 3 with hv3 | hv3
          · have hu4 : u.val = 4 := by omega
            simp [hv3, hu4]
          · have hu0 : u.val ≠ 0 := by omega
            have hu1 : u.val ≠ 1 := by omega
            have hu2 : u.val ≠ 2 := by omega
            have hu3 : u.val ≠ 3 := by omega
            simp only [hv0, hv1, hv2, hv3, hu0, hu1, hu2, hu3, ↓reduceIte, ne_eq]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp at hval
            omega

private lemma pathFivePlusColor_isBColoring {n : ℕ} (hn : 5 ≤ n) :
    (Coloring.mk (pathFivePlusColor n) pathFivePlusColor_valid).IsBColoring := by
  intro i
  fin_cases i
  · refine ⟨⟨1, by omega⟩, by simp [Coloring.mk, pathFivePlusColor], fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨⟨0, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inr rfl)⟩
    · exact ⟨⟨2, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inl rfl)⟩
  · refine ⟨⟨3, by omega⟩, by simp [Coloring.mk, pathFivePlusColor], fun j hj ↦ ?_⟩
    fin_cases j
    · exact ⟨⟨4, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inl rfl)⟩
    · exact absurd rfl hj
    · exact ⟨⟨2, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inr rfl)⟩
  · refine ⟨⟨2, by omega⟩, by simp [Coloring.mk, pathFivePlusColor], fun j hj ↦ ?_⟩
    fin_cases j
    · exact ⟨⟨1, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inr rfl)⟩
    · exact ⟨⟨3, by omega⟩, by simp [Coloring.mk, pathFivePlusColor],
        pathGraph_adj.mpr (Or.inl rfl)⟩
    · exact absurd rfl hj

private lemma pathGraph_degree_le_two (n : ℕ) (v : Fin n) : (pathGraph n).degree v ≤ 2 := by
  classical
  have hsub : (pathGraph n).neighborFinset v ⊆
      ({⟨v.val - 1, by omega⟩, ⟨min (v.val + 1) (n - 1), by omega⟩} : Finset (Fin n)) := by
    intro u hu
    rw [mem_neighborFinset, pathGraph_adj] at hu
    simp only [mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Exact $b$-chromatic number of path graphs `pathGraph n` for all `n ≥ 2`:
$\varphi(P_2) = \varphi(P_3) = \varphi(P_4) = 2$ and $\varphi(P_n) = 3$ for $n \ge 5$. -/
theorem bChromaticNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).bChromaticNumber = if n ≤ 4 then 2 else 3 := by
  split_ifs with hle4
  · interval_cases n
    · have h2 : pathGraph 2 = completeGraph (Fin 2) := by
        ext u v; fin_cases u <;> fin_cases v <;> simp [pathGraph_adj]
      rw [h2, bChromaticNumber_completeGraph, Fintype.card_fin]
    · apply le_antisymm
      · refine bChromaticNumber_le_of_forall_not_isBColoring fun k hk c hc ↦ ?_
        have hcnt := hc.card_le_card_degree_ge
        simp only [Fintype.card_fin] at hcnt
        have hle :
            (Finset.univ.filter fun v : Fin 3 ↦ k - 1 ≤ (pathGraph 3).degree v).card ≤ 1 := by
          have hsub : Finset.univ.filter (fun v : Fin 3 ↦ k - 1 ≤ (pathGraph 3).degree v) ⊆
              ({1} : Finset (Fin 3)) := by
            intro v hv
            rw [mem_filter] at hv
            fin_cases v
            · dsimp at hv
              have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
              omega
            · simp
            · dsimp at hv
              have hdeg2 : (pathGraph 3).degree 2 = 1 := by decide
              omega
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · let c : (pathGraph 3).Coloring (Fin 2) :=
          Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) (by
            intro u v hadj
            rw [pathGraph_adj] at hadj
            simp only [ne_eq, Fin.mk.injEq]
            omega)
        refine le_bChromaticNumber c fun i ↦ ?_
        fin_cases i
        · refine ⟨0, rfl, fun j hj ↦ ?_⟩
          fin_cases j
          · exact absurd rfl hj
          · exact ⟨1, rfl, pathGraph_adj.mpr (Or.inl rfl)⟩
        · refine ⟨1, rfl, fun j hj ↦ ?_⟩
          fin_cases j
          · exact ⟨0, rfl, pathGraph_adj.mpr (Or.inr rfl)⟩
          · exact absurd rfl hj
    · apply le_antisymm
      · refine bChromaticNumber_le_of_forall_not_isBColoring fun k hk c hc ↦ ?_
        have hcnt := hc.card_le_card_degree_ge
        simp only [Fintype.card_fin] at hcnt
        have hle :
            (Finset.univ.filter fun v : Fin 4 ↦ k - 1 ≤ (pathGraph 4).degree v).card ≤ 2 := by
          have hsub : Finset.univ.filter (fun v : Fin 4 ↦ k - 1 ≤ (pathGraph 4).degree v) ⊆
              ({1, 2} : Finset (Fin 4)) := by
            intro v hv
            rw [mem_filter] at hv
            fin_cases v
            · dsimp at hv
              have hdeg0 : (pathGraph 4).degree 0 = 1 := by decide
              omega
            · simp
            · simp
            · dsimp at hv
              have hdeg3 : (pathGraph 4).degree 3 = 1 := by decide
              omega
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      · let c : (pathGraph 4).Coloring (Fin 2) :=
          Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by omega)⟩) (by
            intro u v hadj
            rw [pathGraph_adj] at hadj
            simp only [ne_eq, Fin.mk.injEq]
            omega)
        refine le_bChromaticNumber c fun i ↦ ?_
        fin_cases i
        · refine ⟨0, rfl, fun j hj ↦ ?_⟩
          fin_cases j
          · exact absurd rfl hj
          · exact ⟨1, rfl, pathGraph_adj.mpr (Or.inl rfl)⟩
        · refine ⟨1, rfl, fun j hj ↦ ?_⟩
          fin_cases j
          · exact ⟨0, rfl, pathGraph_adj.mpr (Or.inr rfl)⟩
          · exact absurd rfl hj
  · have hn5 : 5 ≤ n := by omega
    apply le_antisymm
    · have hmax : (pathGraph n).maxDegree ≤ 2 :=
        maxDegree_le_of_forall_degree_le _ _ (pathGraph_degree_le_two n)
      exact (pathGraph n).bChromaticNumber_le_maxDegree_add_one.trans (by omega)
    · exact le_bChromaticNumber _ (pathFivePlusColor_isBColoring hn5)

private def cycleSixPlusColor (n : ℕ) (x : Fin n) : Fin 3 :=
  if x.val = 0 then 0
  else if x.val = 1 then 1
  else if x.val = 2 then 2
  else if x.val = 3 then 0
  else if x.val = n - 1 then 2
  else if x.val % 2 = 0 then 1
  else 0

private lemma cycleSixPlusColor_ne_of_mod_eq {n : ℕ} (hn : 6 ≤ n) {u v : Fin n}
    (h : (u.val + 1) % n = v.val) : cycleSixPlusColor n u ≠ cycleSixPlusColor n v := by
  have hv_eq : v.val = if u.val = n - 1 then 0 else u.val + 1 := by
    split_ifs with hun1
    · rw [← h, hun1]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · rw [← h]
      exact Nat.mod_eq_of_lt (by omega)
  dsimp [cycleSixPlusColor]
  split_ifs at hv_eq ⊢ <;> intro heq <;>
    first
    | exact absurd (congrArg Fin.val heq) (by decide)
    | omega

private lemma cycleSixPlusColor_valid {n : ℕ} (hn : 6 ≤ n) {u v : Fin n}
    (hadj : (cycleGraph n).Adj u v) : cycleSixPlusColor n u ≠ cycleSixPlusColor n v := by
  have hadj' : (u.val + 1) % n = v.val ∨ (v.val + 1) % n = u.val := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [cycleGraph_adj'] at hadj
    rcases hadj with h | h
    · right
      rw [Fin.val_sub] at h
      by_cases huv : v.val ≤ u.val
      · have hsub : u.val - v.val = 1 := by
          have : (m + 2 - v.val + u.val) % (m + 2) = (u.val - v.val) % (m + 2) := by
            have : m + 2 - v.val + u.val = (m + 2) + (u.val - v.val) := by omega
            rw [this, Nat.add_mod_left]
          rw [this, Nat.mod_eq_of_lt (by omega)] at h
          exact h
        have hlt : v.val + 1 < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hlt : m + 2 - v.val + u.val < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        by_cases hv : v.val + 1 < m + 2
        · rw [Nat.mod_eq_of_lt hv]; omega
        · have hv_eq : v.val + 1 = m + 2 := by omega
          rw [hv_eq, Nat.mod_self]; omega
    · left
      rw [Fin.val_sub] at h
      by_cases hvu : u.val ≤ v.val
      · have hsub : v.val - u.val = 1 := by
          have : (m + 2 - u.val + v.val) % (m + 2) = (v.val - u.val) % (m + 2) := by
            have : m + 2 - u.val + v.val = (m + 2) + (v.val - u.val) := by omega
            rw [this, Nat.add_mod_left]
          rw [this, Nat.mod_eq_of_lt (by omega)] at h
          exact h
        have hlt : u.val + 1 < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hlt : m + 2 - u.val + v.val < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt] at h
        by_cases hu : u.val + 1 < m + 2
        · rw [Nat.mod_eq_of_lt hu]; omega
        · have hu_eq : u.val + 1 = m + 2 := by omega
          rw [hu_eq, Nat.mod_self]; omega
  rcases hadj' with h | h
  · exact cycleSixPlusColor_ne_of_mod_eq hn h
  · exact (cycleSixPlusColor_ne_of_mod_eq hn h).symm

private lemma cycleGraph_adj_of_succ {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : k + 1 < n) :
    (cycleGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [cycleGraph_adj]
  right
  ext
  simp only [Fin.val_sub, Fin.val_one']
  have : m + 2 - k + (k + 1) = (m + 2) + 1 := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycleSixPlusColor_isBColoring {n : ℕ} (hn : 6 ≤ n) :
    (Coloring.mk (cycleSixPlusColor n) (cycleSixPlusColor_valid hn)).IsBColoring := by
  have hn3 : 3 ≤ n := by omega
  have h0 : cycleSixPlusColor n ⟨0, by omega⟩ = 0 := by simp [cycleSixPlusColor]
  have h1 : cycleSixPlusColor n ⟨1, by omega⟩ = 1 := by simp [cycleSixPlusColor]
  have h2 : cycleSixPlusColor n ⟨2, by omega⟩ = 2 := by simp [cycleSixPlusColor]
  have h3 : cycleSixPlusColor n ⟨3, by omega⟩ = 0 := by simp [cycleSixPlusColor]
  have h4 : cycleSixPlusColor n ⟨4, by omega⟩ = 1 := by
    simp [cycleSixPlusColor, show (4 : ℕ) ≠ n - 1 by omega]
  intro i
  fin_cases i
  · refine ⟨⟨3, by omega⟩, h3, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact ⟨⟨4, by omega⟩, h4, cycleGraph_adj_of_succ hn3 3 (by omega)⟩
    · exact ⟨⟨2, by omega⟩, h2, (cycleGraph_adj_of_succ hn3 2 (by omega)).symm⟩
  · refine ⟨⟨1, by omega⟩, h1, fun j hj ↦ ?_⟩
    fin_cases j
    · exact ⟨⟨0, by omega⟩, h0, (cycleGraph_adj_of_succ hn3 0 (by omega)).symm⟩
    · exact absurd rfl hj
    · exact ⟨⟨2, by omega⟩, h2, cycleGraph_adj_of_succ hn3 1 (by omega)⟩
  · refine ⟨⟨2, by omega⟩, h2, fun j hj ↦ ?_⟩
    fin_cases j
    · exact ⟨⟨3, by omega⟩, h3, cycleGraph_adj_of_succ hn3 2 (by omega)⟩
    · exact ⟨⟨1, by omega⟩, h1, (cycleGraph_adj_of_succ hn3 1 (by omega)).symm⟩
    · exact absurd rfl hj

private lemma cycleGraph_degree_le_two {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (cycleGraph n).degree v ≤ 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hsub : (cycleGraph (m + 2)).neighborFinset v ⊆ ({v + 1, v - 1} : Finset (Fin (m + 2))) := by
    intro u hu
    rw [mem_neighborFinset, cycleGraph_adj] at hu
    simp only [mem_insert, mem_singleton]
    rcases hu with h | h
    · right; exact eq_sub_of_add_eq ((sub_eq_iff_eq_add.mp h).trans (add_comm 1 u)).symm
    · left; exact (sub_eq_iff_eq_add.mp h).trans (add_comm 1 v)
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- The $b$-chromatic number of a complete bipartite graph `completeBipartiteGraph V W` with
nonempty finite parts is `2`. -/
theorem bChromaticNumber_completeBipartiteGraph (V W : Type*) [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] :
    (completeBipartiteGraph V W).bChromaticNumber = 2 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  apply le_antisymm
  · refine bChromaticNumber_le_of_forall_not_isBColoring fun k hk c hc ↦ ?_
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    obtain ⟨x0, hx0, hadj0⟩ := hc i0
    obtain ⟨x1, hx1, hadj1⟩ := hc i1
    obtain ⟨x2, hx2, hadj2⟩ := hc i2
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
    have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
    rcases x0 with v0 | w0 <;> rcases x1 with v1 | w1 <;> rcases x2 with v2 | w2
    · obtain ⟨y, hy, h0y⟩ := hadj0 i1 h01.symm
      rcases y with vy | wy
      · simp at h0y
      · have h1y : (completeBipartiteGraph V W).Adj (.inl v1) (.inr wy) := by simp
        exact c.valid h1y (hx1.trans hy.symm)
    · obtain ⟨y, hy, h0y⟩ := hadj0 i1 h01.symm
      rcases y with vy | wy
      · simp at h0y
      · have h1y : (completeBipartiteGraph V W).Adj (.inl v1) (.inr wy) := by simp
        exact c.valid h1y (hx1.trans hy.symm)
    · obtain ⟨y, hy, h0y⟩ := hadj0 i2 h02.symm
      rcases y with vy | wy
      · simp at h0y
      · have h2y : (completeBipartiteGraph V W).Adj (.inl v2) (.inr wy) := by simp
        exact c.valid h2y (hx2.trans hy.symm)
    · obtain ⟨y, hy, h1y⟩ := hadj1 i2 h12.symm
      rcases y with vy | wy
      · have h2y : (completeBipartiteGraph V W).Adj (.inr w2) (.inl vy) := by simp
        exact c.valid h2y (hx2.trans hy.symm)
      · simp at h1y
    · obtain ⟨y, hy, h1y⟩ := hadj1 i2 h12.symm
      rcases y with vy | wy
      · simp at h1y
      · have h2y : (completeBipartiteGraph V W).Adj (.inl v2) (.inr wy) := by simp
        exact c.valid h2y (hx2.trans hy.symm)
    · obtain ⟨y, hy, h0y⟩ := hadj0 i2 h02.symm
      rcases y with vy | wy
      · have h2y : (completeBipartiteGraph V W).Adj (.inr w2) (.inl vy) := by simp
        exact c.valid h2y (hx2.trans hy.symm)
      · simp at h0y
    · obtain ⟨y, hy, h0y⟩ := hadj0 i1 h01.symm
      rcases y with vy | wy
      · have h1y : (completeBipartiteGraph V W).Adj (.inr w1) (.inl vy) := by simp
        exact c.valid h1y (hx1.trans hy.symm)
      · simp at h0y
    · obtain ⟨y, hy, h0y⟩ := hadj0 i1 h01.symm
      rcases y with vy | wy
      · have h1y : (completeBipartiteGraph V W).Adj (.inr w1) (.inl vy) := by simp
        exact c.valid h1y (hx1.trans hy.symm)
      · simp at h0y
  · obtain ⟨v0⟩ := ‹Nonempty V›
    obtain ⟨w0⟩ := ‹Nonempty W›
    let c : (completeBipartiteGraph V W).Coloring (Fin 2) :=
      Coloring.mk (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (by
        intro x y hadj
        rcases x with v | w <;> rcases y with v' | w' <;> simp at hadj ⊢)
    refine le_bChromaticNumber c fun i ↦ ?_
    fin_cases i
    · refine ⟨.inl v0, rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact absurd rfl hj
      · exact ⟨.inr w0, rfl, by simp⟩
    · refine ⟨.inr w0, rfl, fun j hj ↦ ?_⟩
      fin_cases j
      · exact ⟨.inl v0, rfl, by simp⟩
      · exact absurd rfl hj

/-- Exact $b$-chromatic number of cycle graphs `cycleGraph n` for all `n ≥ 3`:
$\varphi(C_4) = 2$ and $\varphi(C_n) = 3$ for all $n \ge 3$ with $n \ne 4$. -/
theorem bChromaticNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).bChromaticNumber = if n = 4 then 2 else 3 := by
  split_ifs with hn4
  · subst hn4
    have hiso : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) :=
      { toFun := fun v : Fin 4 ↦
          if v.val % 2 = 0 then .inl ⟨v.val / 2, by omega⟩ else .inr ⟨v.val / 2, by omega⟩
        invFun := Sum.elim
          (fun a : Fin 2 ↦ (⟨2 * a.val, by omega⟩ : Fin 4))
          (fun b : Fin 2 ↦ (⟨2 * b.val + 1, by omega⟩ : Fin 4))
        left_inv := fun v ↦ by fin_cases v <;> decide
        right_inv := fun x ↦ by
          rcases x with a | b
          · fin_cases a <;> decide
          · fin_cases b <;> decide
        map_rel_iff' := by
          intro u v
          fin_cases u <;> fin_cases v <;> dsimp [completeBipartiteGraph] <;> decide }
    rw [hiso.bChromaticNumber_eq, bChromaticNumber_completeBipartiteGraph]
  · rcases eq_or_ne n 3 with rfl | hn3
    · have h3 : cycleGraph 3 = completeGraph (Fin 3) := by
        ext u v; fin_cases u <;> fin_cases v <;> decide
      rw [h3, bChromaticNumber_completeGraph, Fintype.card_fin]
    · rcases eq_or_ne n 5 with rfl | hn5ne
      · apply le_antisymm
        · have hmax : (cycleGraph 5).maxDegree ≤ 2 :=
            maxDegree_le_of_forall_degree_le _ _ (cycleGraph_degree_le_two hn)
          exact (cycleGraph 5).bChromaticNumber_le_maxDegree_add_one.trans (by omega)
        · let c5 : (cycleGraph 5).Coloring (Fin 3) :=
            Coloring.mk ![0, 1, 2, 0, 1] (by
              intro u v hadj; fin_cases u <;> fin_cases v <;> revert hadj <;> decide)
          refine le_bChromaticNumber c5 fun i ↦ ?_
          fin_cases i
          · refine ⟨3, rfl, fun j hj ↦ ?_⟩
            fin_cases j
            · exact absurd rfl hj
            · exact ⟨4, rfl, by decide⟩
            · exact ⟨2, rfl, by decide⟩
          · refine ⟨1, rfl, fun j hj ↦ ?_⟩
            fin_cases j
            · exact ⟨0, rfl, by decide⟩
            · exact absurd rfl hj
            · exact ⟨2, rfl, by decide⟩
          · refine ⟨2, rfl, fun j hj ↦ ?_⟩
            fin_cases j
            · exact ⟨3, rfl, by decide⟩
            · exact ⟨1, rfl, by decide⟩
            · exact absurd rfl hj
      · have hn6 : 6 ≤ n := by omega
        apply le_antisymm
        · have hmax : (cycleGraph n).maxDegree ≤ 2 :=
            maxDegree_le_of_forall_degree_le _ _ (cycleGraph_degree_le_two hn)
          exact (cycleGraph n).bChromaticNumber_le_maxDegree_add_one.trans (by omega)
        · exact le_bChromaticNumber _ (cycleSixPlusColor_isBColoring hn6)

end ClassicalGraphs

end SimpleGraph
