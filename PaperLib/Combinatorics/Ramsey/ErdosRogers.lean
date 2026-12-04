module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.LocallySparseIndep

/-!
# The Erdős–Rogers Function and the Bollobás–Hind Lower Bound

This module defines the Erdős–Rogers extremal invariant $f_{s,t}(n)$ (`SimpleGraph.erdosRogers`)
and the maximum $K_s$-free induced subgraph cardinality $\alpha_s(G)$
(`SimpleGraph.maxCliqueFreeSubgraphCard`) for finite simple graphs, develops their structural,
monotonicity, and isomorphism API, proves the Bollobás–Hind (1991) lower bound for $t = s + 1$, and
exhibits the pentagon $C_5$ sharpness witness.

## Main declarations

- `SimpleGraph.maxCliqueFreeSubgraphCard`, `SimpleGraph.maxCliqueFreeSubgraphCard_def`,
  `SimpleGraph.le_maxCliqueFreeSubgraphCard`, `SimpleGraph.maxCliqueFreeSubgraphCard_le_card`,
  `SimpleGraph.indepNum_le_maxCliqueFreeSubgraphCard`,
  `SimpleGraph.maxCliqueFreeSubgraphCard_lt_iff`,
  `SimpleGraph.Iso.maxCliqueFreeSubgraphCard_eq`:
  maximum cardinality of a $K_s$-free induced subgraph and its basic API.
- `SimpleGraph.erdosRogers`, `SimpleGraph.erdosRogers_def`,
  `SimpleGraph.erdosRogers_of_fintypeCard_eq`,
  `SimpleGraph.exists_cliqueFree_maxCliqueFreeSubgraphCard_eq_erdosRogers`,
  `SimpleGraph.erdosRogers_le_maxCliqueFreeSubgraphCard`,
  `SimpleGraph.le_erdosRogers_iff`, `SimpleGraph.erdosRogers_mono_left`,
  `SimpleGraph.erdosRogers_mono_right`, `SimpleGraph.erdosRogers_pos`:
  the Erdős–Rogers function $f_{s,t}(n)$ and its monotonicity and structural API.
- `SimpleGraph.cliqueFreeOn_neighborFinset`,
  `SimpleGraph.card_le_maxCliqueFreeSubgraphCard_mul_succ`,
  `SimpleGraph.le_erdosRogers_mul_succ`, `SimpleGraph.le_erdosRogers_succ`,
  `SimpleGraph.sqrt_div_two_le_erdosRogers_succ`:
  the Bollobás–Hind bound for $t = s + 1$.
- `SimpleGraph.erdosRogers_two_three_five_lt_sqrt`:
  pentagon sharpness witness showing $f_{2,3}(5) \le 2 < \sqrt{5}$.
-/

public section

open Finset Fintype

namespace SimpleGraph

/-! ### 1. Maximum `K_s`-Free Induced Subgraph Size and Erdős–Rogers Function -/

section Defs

/-- Maximum cardinality of a $K_s$-free vertex subset in a finite simple graph `G` (returning `0`
if no such subset exists, which happens only when `s = 0`). -/
noncomputable def maxCliqueFreeSubgraphCard {V : Type*} (G : SimpleGraph V)
    (s : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, G.CliqueFreeOn (S : Set V) s ∧ S.card = k}

/-- Definitional unfolding of `SimpleGraph.maxCliqueFreeSubgraphCard`. -/
theorem maxCliqueFreeSubgraphCard_def {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    G.maxCliqueFreeSubgraphCard s =
      sSup {k : ℕ | ∃ S : Finset V, G.CliqueFreeOn (S : Set V) s ∧ S.card = k} := by
  rfl

private lemma bddAbove_cliqueFreeSubgraphCard {V : Type*} [Finite V] (G : SimpleGraph V)
    (s : ℕ) :
    BddAbove {k : ℕ | ∃ S : Finset V, G.CliqueFreeOn (S : Set V) s ∧ S.card = k} := by
  have := Fintype.ofFinite V
  exact ⟨Fintype.card V, by rintro _ ⟨S, -, rfl⟩; exact S.card_le_univ⟩

private lemma nonempty_cliqueFreeSubgraphCard {V : Type*} (G : SimpleGraph V)
    {s : ℕ} (hs : 1 ≤ s) :
    {k : ℕ | ∃ S : Finset V, G.CliqueFreeOn (S : Set V) s ∧ S.card = k}.Nonempty :=
  ⟨0, ∅, by simp [Nat.ne_of_gt hs], Finset.card_empty⟩

/-- For `s = 0`, `G.maxCliqueFreeSubgraphCard 0 = 0`. -/
@[simp]
theorem maxCliqueFreeSubgraphCard_zero {V : Type*} (G : SimpleGraph V) :
    G.maxCliqueFreeSubgraphCard 0 = 0 := by
  have hemp : {k : ℕ | ∃ S : Finset V, G.CliqueFreeOn (S : Set V) 0 ∧ S.card = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro S hcf _
    exact hcf (Finset.coe_subset.mpr (Finset.empty_subset S)) (isNClique_empty.mpr rfl)
  rw [← Nat.le_zero, maxCliqueFreeSubgraphCard_def, hemp]
  exact csSup_le' fun _ h ↦ False.elim h

/-- For `s = 1`, `G.maxCliqueFreeSubgraphCard 1 = 0`. -/
@[simp]
theorem maxCliqueFreeSubgraphCard_one {V : Type*} (G : SimpleGraph V) :
    G.maxCliqueFreeSubgraphCard 1 = 0 := by
  rw [← Nat.le_zero, maxCliqueFreeSubgraphCard_def]
  refine csSup_le (nonempty_cliqueFreeSubgraphCard G le_rfl) ?_
  rintro k ⟨S, hS, rfl⟩
  rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  exact hS (by simpa using hv) (isNClique_singleton.mpr rfl)

/-- Any $K_s$-free vertex finset `S` has cardinality at most `G.maxCliqueFreeSubgraphCard s`. -/
theorem le_maxCliqueFreeSubgraphCard {V : Type*} [Finite V] {G : SimpleGraph V} {s : ℕ}
    {S : Finset V} (hS : G.CliqueFreeOn (S : Set V) s) :
    S.card ≤ G.maxCliqueFreeSubgraphCard s := by
  rw [maxCliqueFreeSubgraphCard_def]
  exact le_csSup (bddAbove_cliqueFreeSubgraphCard G s) ⟨S, hS, rfl⟩

/-- `G.maxCliqueFreeSubgraphCard s` is at most the number of vertices of `G`. -/
theorem maxCliqueFreeSubgraphCard_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    G.maxCliqueFreeSubgraphCard s ≤ Fintype.card V := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  · rw [maxCliqueFreeSubgraphCard_def]
    refine csSup_le (nonempty_cliqueFreeSubgraphCard G hs) ?_
    rintro _ ⟨S, -, rfl⟩
    exact S.card_le_univ

/-- For `1 ≤ s`, there exists a $K_s$-free vertex finset achieving
`G.maxCliqueFreeSubgraphCard s`. -/
theorem exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard {V : Type*} [Finite V]
    (G : SimpleGraph V) {s : ℕ} (hs : 1 ≤ s) :
    ∃ S : Finset V, G.CliqueFreeOn (S : Set V) s ∧ S.card = G.maxCliqueFreeSubgraphCard s := by
  rw [maxCliqueFreeSubgraphCard_def]
  exact Nat.sSup_mem (nonempty_cliqueFreeSubgraphCard G hs) (bddAbove_cliqueFreeSubgraphCard G s)

/-- Monotonicity of `SimpleGraph.maxCliqueFreeSubgraphCard` in `s`. -/
theorem maxCliqueFreeSubgraphCard_mono {V : Type*} [Finite V] (G : SimpleGraph V)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    G.maxCliqueFreeSubgraphCard s₁ ≤ G.maxCliqueFreeSubgraphCard s₂ := by
  rcases s₁.eq_zero_or_pos with rfl | hs₁
  · simp
  · obtain ⟨S, hS, hcard⟩ := G.exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard hs₁
    exact hcard ▸ le_maxCliqueFreeSubgraphCard (CliqueFreeOn.mono G hs hS)

/-- If `2 ≤ s`, then `G.indepNum ≤ G.maxCliqueFreeSubgraphCard s`. -/
theorem indepNum_le_maxCliqueFreeSubgraphCard {V : Type*} [Finite V] (G : SimpleGraph V)
    {s : ℕ} (hs : 2 ≤ s) : G.indepNum ≤ G.maxCliqueFreeSubgraphCard s := by
  obtain ⟨I, hI_ind, hI_card⟩ := G.exists_isNIndepSet_indepNum
  have hI_cf2 : G.CliqueFreeOn (I : Set V) 2 :=
    (cliqueFreeOn_two G).mpr fun a ha b hb hab hadj ↦ hI_ind ha hb hab hadj
  exact hI_card ▸ le_maxCliqueFreeSubgraphCard (CliqueFreeOn.mono G hs hI_cf2)

/-- If `1 ≤ s` and `a ≤ Fintype.card V`, then `G.maxCliqueFreeSubgraphCard s < a` holds iff every
`a`-element vertex subset contains an `s`-clique. -/
theorem maxCliqueFreeSubgraphCard_lt_iff {V : Type*} [Fintype V] (G : SimpleGraph V) {s a : ℕ}
    (hs : 1 ≤ s) (_ha : a ≤ Fintype.card V) :
    G.maxCliqueFreeSubgraphCard s < a ↔
      ∀ S : Finset V, S.card = a → ∃ T ⊆ S, G.IsNClique s T := by
  constructor
  · intro hlt S hSa
    by_contra! hno
    have hcf : G.CliqueFreeOn (S : Set V) s := fun T hTS hT ↦
      hno T (Finset.coe_subset.mp hTS) hT
    exact absurd (hSa ▸ le_maxCliqueFreeSubgraphCard hcf) (not_le_of_gt hlt)
  · intro h
    obtain ⟨S, hS, hcard⟩ := G.exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard hs
    by_contra! hle
    obtain ⟨T, hTS, hTa⟩ := Finset.exists_subset_card_eq (hcard ▸ hle)
    obtain ⟨C, hCT, hC⟩ := h T hTa
    exact hS (Finset.coe_subset.mpr (hCT.trans hTS)) hC

private lemma maxCliqueFreeSubgraphCard_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {GA : SimpleGraph A} {HB : SimpleGraph B} (f : GA ≃g HB) (s : ℕ) :
    GA.maxCliqueFreeSubgraphCard s ≤ HB.maxCliqueFreeSubgraphCard s := by
  classical
  rcases s.eq_zero_or_pos with rfl | hs
  · simp
  · obtain ⟨S, hS, hcard⟩ := GA.exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard hs
    have himg : HB.CliqueFreeOn ((S.map f.toEquiv.toEmbedding) : Set B) s := by
      intro T hT hTc
      let T' : Finset A := T.preimage f.toEquiv.toEmbedding f.injective.injOn
      have hT'_eq : T'.map f.toEquiv.toEmbedding = T := by
        ext y
        simp only [T', Finset.mem_map, Finset.mem_preimage, Equiv.toEmbedding_apply,
          RelIso.coe_fn_toEquiv]
        refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
        have hyS : y ∈ S.map f.toEquiv.toEmbedding := hT hy
        obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hyS
        exact ⟨x, hy, rfl⟩
      have hT'_sub : (T' : Set A) ⊆ S := by
        intro x hx
        have hfx : f x ∈ S.map f.toEquiv.toEmbedding := hT (Finset.mem_preimage.mp hx)
        obtain ⟨x', hx', hfx'⟩ := Finset.mem_map.mp hfx
        exact f.injective hfx' ▸ hx'
      have hT'_clique : GA.IsNClique s T' := by
        rw [isNClique_iff] at hTc ⊢
        refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
        · rw [← f.map_adj_iff]
          exact hTc.1 (Finset.mem_preimage.mp hu) (Finset.mem_preimage.mp hv)
            (fun h ↦ huv (f.injective h))
        · simpa [Finset.card_map] using (congrArg Finset.card hT'_eq).trans hTc.2
      exact hS hT'_sub hT'_clique
    have hle' := le_maxCliqueFreeSubgraphCard himg
    simpa [hcard] using hle'

/-- Graph isomorphisms preserve `SimpleGraph.maxCliqueFreeSubgraphCard`. -/
theorem Iso.maxCliqueFreeSubgraphCard_eq {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (s : ℕ) :
    G.maxCliqueFreeSubgraphCard s = H.maxCliqueFreeSubgraphCard s :=
  le_antisymm (maxCliqueFreeSubgraphCard_le_of_iso e s)
    (maxCliqueFreeSubgraphCard_le_of_iso e.symm s)

/-- The **Erdős–Rogers function** $f_{s,t}(n)$: the minimum over all $K_t$-free simple graphs $G$
on `Fin n` of the largest cardinality of a $K_s$-free induced subgraph of $G$ (returning `0` when
no $K_t$-free graph on `n` vertices exists). -/
noncomputable def erdosRogers (s t n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ G : SimpleGraph (Fin n),
    G.CliqueFree t ∧ G.maxCliqueFreeSubgraphCard s = k}

/-- Definitional unfolding of `SimpleGraph.erdosRogers`. -/
theorem erdosRogers_def (s t n : ℕ) :
    erdosRogers s t n =
      sInf {k : ℕ | ∃ G : SimpleGraph (Fin n),
        G.CliqueFree t ∧ G.maxCliqueFreeSubgraphCard s = k} := by
  rfl

private lemma nonempty_erdosRogersSet {s t n : ℕ} (ht : 2 ≤ t) :
    {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.CliqueFree t ∧ G.maxCliqueFreeSubgraphCard s = k}.Nonempty :=
  ⟨_, ⊥, cliqueFree_bot ht, rfl⟩

/-- For `2 ≤ t`, there exists a $K_t$-free graph on `Fin n` attaining `erdosRogers s t n`. -/
theorem exists_cliqueFree_maxCliqueFreeSubgraphCard_eq_erdosRogers {s t n : ℕ} (ht : 2 ≤ t) :
    ∃ G : SimpleGraph (Fin n),
      G.CliqueFree t ∧ G.maxCliqueFreeSubgraphCard s = erdosRogers s t n := by
  rw [erdosRogers_def]
  exact Nat.sInf_mem (nonempty_erdosRogersSet ht)

/-- Transport of `SimpleGraph.erdosRogers` to any finite vertex type `V` with
`Fintype.card V = n`. -/
theorem erdosRogers_of_fintypeCard_eq {V : Type*} [Fintype V] (s t : ℕ) {n : ℕ}
    (hc : Fintype.card V = n) :
    erdosRogers s t n =
      sInf {k : ℕ | ∃ G : SimpleGraph V, G.CliqueFree t ∧ G.maxCliqueFreeSubgraphCard s = k} := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hc
  rw [erdosRogers_def]
  congr 1
  ext k
  constructor
  · rintro ⟨G, hcf, rfl⟩
    refine ⟨G.comap e, hcf.comap (Iso.comap e G).toCopy.isContained, ?_⟩
    exact (Iso.comap e G).maxCliqueFreeSubgraphCard_eq s
  · rintro ⟨G, hcf, rfl⟩
    refine ⟨G.comap e.symm, hcf.comap (Iso.comap e.symm G).toCopy.isContained, ?_⟩
    exact (Iso.comap e.symm G).maxCliqueFreeSubgraphCard_eq s

/-- Any $K_t$-free graph `G` on `V` satisfies `erdosRogers s t (Fintype.card V) ≤
G.maxCliqueFreeSubgraphCard s`. -/
theorem erdosRogers_le_maxCliqueFreeSubgraphCard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s t : ℕ} (hcf : G.CliqueFree t) :
    erdosRogers s t (Fintype.card V) ≤ G.maxCliqueFreeSubgraphCard s := by
  rw [erdosRogers_of_fintypeCard_eq s t rfl]
  exact Nat.sInf_le ⟨G, hcf, rfl⟩

/-- For `2 ≤ t`, `m ≤ erdosRogers s t n` iff every $K_t$-free graph on `Fin n` has a $K_s$-free
induced subgraph of size at least `m`. -/
theorem le_erdosRogers_iff {s t n m : ℕ} (ht : 2 ≤ t) :
    m ≤ erdosRogers s t n ↔
      ∀ G : SimpleGraph (Fin n), G.CliqueFree t → m ≤ G.maxCliqueFreeSubgraphCard s := by
  refine ⟨fun h G hcf ↦ h.trans (by simpa using erdosRogers_le_maxCliqueFreeSubgraphCard hcf), ?_⟩
  intro h
  rw [erdosRogers_def]
  refine le_csInf (nonempty_erdosRogersSet ht) ?_
  rintro _ ⟨G, hcf, rfl⟩
  exact h G hcf

private lemma cliqueFree_one_fin_zero : (⊥ : SimpleGraph (Fin 0)).CliqueFree 1 := by
  rw [cliqueFree_one]; exact inferInstance

private lemma nat_sInf_empty_eq_zero {S : Set ℕ} (h : S = ∅) : sInf S = 0 := by
  subst h; simp

/-- On `0` vertices, `erdosRogers s t 0 = 0`. -/
@[simp]
theorem erdosRogers_zero_vertices (s t : ℕ) : erdosRogers s t 0 = 0 := by
  rw [← Nat.le_zero]
  rcases t with _ | _ | t
  · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin 0),
        G.CliqueFree 0 ∧ G.maxCliqueFreeSubgraphCard s = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro G hcf _
      exact not_cliqueFree_zero hcf
    rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]
  · exact (erdosRogers_le_maxCliqueFreeSubgraphCard (s := s) cliqueFree_one_fin_zero).trans
      (by simpa using (⊥ : SimpleGraph (Fin 0)).maxCliqueFreeSubgraphCard_le_card s)
  · exact (erdosRogers_le_maxCliqueFreeSubgraphCard (s := s)
      (cliqueFree_bot (by omega : 2 ≤ t + 2) : (⊥ : SimpleGraph (Fin 0)).CliqueFree _)).trans
      (by simpa using (⊥ : SimpleGraph (Fin 0)).maxCliqueFreeSubgraphCard_le_card s)

/-- For `s = 0`, `erdosRogers 0 t n = 0`. -/
@[simp]
theorem erdosRogers_zero_left (t n : ℕ) : erdosRogers 0 t n = 0 := by
  rw [← Nat.le_zero]
  rcases le_or_gt 2 t with ht | ht
  · have hle := erdosRogers_le_maxCliqueFreeSubgraphCard
      (cliqueFree_bot ht : (⊥ : SimpleGraph (Fin n)).CliqueFree t) (s := 0)
    rwa [maxCliqueFreeSubgraphCard_zero, Fintype.card_fin] at hle
  · have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.CliqueFree 0 ∧ G.maxCliqueFreeSubgraphCard 0 = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro G hcf _; exact not_cliqueFree_zero hcf
      rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]
    · rcases n.eq_zero_or_pos with rfl | hn
      · have hle := erdosRogers_le_maxCliqueFreeSubgraphCard cliqueFree_one_fin_zero (s := 0)
        rwa [maxCliqueFreeSubgraphCard_zero, Fintype.card_fin] at hle
      · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
            G.CliqueFree 1 ∧ G.maxCliqueFreeSubgraphCard 0 = k} = ∅ := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro G hcf _; rw [cliqueFree_one] at hcf; exact hcf.false ⟨0, hn⟩
        rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]

/-- For `s = 1`, `erdosRogers 1 t n = 0`. -/
@[simp]
theorem erdosRogers_one_left (t n : ℕ) : erdosRogers 1 t n = 0 := by
  rw [← Nat.le_zero]
  rcases le_or_gt 2 t with ht | ht
  · have hle := erdosRogers_le_maxCliqueFreeSubgraphCard
      (cliqueFree_bot ht : (⊥ : SimpleGraph (Fin n)).CliqueFree t) (s := 1)
    rwa [maxCliqueFreeSubgraphCard_one, Fintype.card_fin] at hle
  · have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl
    · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.CliqueFree 0 ∧ G.maxCliqueFreeSubgraphCard 1 = k} = ∅ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro G hcf _; exact not_cliqueFree_zero hcf
      rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]
    · rcases n.eq_zero_or_pos with rfl | hn
      · have hle := erdosRogers_le_maxCliqueFreeSubgraphCard cliqueFree_one_fin_zero (s := 1)
        rwa [maxCliqueFreeSubgraphCard_one, Fintype.card_fin] at hle
      · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
            G.CliqueFree 1 ∧ G.maxCliqueFreeSubgraphCard 1 = k} = ∅ := by
          ext k
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro G hcf _; rw [cliqueFree_one] at hcf; exact hcf.false ⟨0, hn⟩
        rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]

/-- For `t = 0`, `erdosRogers s 0 n = 0`. -/
@[simp]
theorem erdosRogers_zero_right (s n : ℕ) : erdosRogers s 0 n = 0 := by
  have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
      G.CliqueFree 0 ∧ G.maxCliqueFreeSubgraphCard s = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro G hcf _; exact not_cliqueFree_zero hcf
  rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]

/-- For `t = 1`, `erdosRogers s 1 n = 0`. -/
@[simp]
theorem erdosRogers_one_right (s n : ℕ) : erdosRogers s 1 n = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact Nat.le_zero.mp ((erdosRogers_le_maxCliqueFreeSubgraphCard cliqueFree_one_fin_zero).trans
      (by have h := (⊥ : SimpleGraph (Fin 0)).maxCliqueFreeSubgraphCard_le_card s; simpa using h))
  · have hemp : {k : ℕ | ∃ G : SimpleGraph (Fin n),
        G.CliqueFree 1 ∧ G.maxCliqueFreeSubgraphCard s = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro G hcf _; rw [cliqueFree_one] at hcf; exact hcf.false ⟨0, hn⟩
    rw [erdosRogers_def, nat_sInf_empty_eq_zero hemp]

/-- Monotonicity of `SimpleGraph.erdosRogers` in the forbidden-subgraph size `s`. -/
theorem erdosRogers_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (t n : ℕ) :
    erdosRogers s₁ t n ≤ erdosRogers s₂ t n := by
  rcases lt_or_ge t 2 with ht | ht
  · have ht01 : t = 0 ∨ t = 1 := by omega
    rcases ht01 with rfl | rfl <;> simp
  · rw [le_erdosRogers_iff ht]
    intro G hcf
    have h1 := erdosRogers_le_maxCliqueFreeSubgraphCard (s := s₁) hcf
    rw [Fintype.card_fin] at h1
    exact h1.trans (G.maxCliqueFreeSubgraphCard_mono hs)

/-- Monotonicity of `SimpleGraph.erdosRogers` in `t`: larger forbidden cliques yield smaller
values (`f_{s, t₂}(n) ≤ f_{s, t₁}(n)` for `2 ≤ t₁ ≤ t₂`). -/
theorem erdosRogers_mono_right (s : ℕ) {t₁ t₂ : ℕ} (ht₁ : 2 ≤ t₁) (ht : t₁ ≤ t₂) (n : ℕ) :
    erdosRogers s t₂ n ≤ erdosRogers s t₁ n := by
  rw [le_erdosRogers_iff ht₁]
  intro G hcf
  simpa using erdosRogers_le_maxCliqueFreeSubgraphCard (hcf.mono ht)

/-- For `2 ≤ t`, `erdosRogers s t n ≤ n`. -/
theorem erdosRogers_le_card (s : ℕ) {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    erdosRogers s t n ≤ n := by
  have h1 := erdosRogers_le_maxCliqueFreeSubgraphCard (s := s)
    (cliqueFree_bot ht : (⊥ : SimpleGraph (Fin n)).CliqueFree t)
  have h2 := (⊥ : SimpleGraph (Fin n)).maxCliqueFreeSubgraphCard_le_card s
  rw [Fintype.card_fin] at h1 h2
  exact h1.trans h2

/-- If `2 ≤ s`, `2 ≤ t`, and `1 ≤ n`, then `1 ≤ erdosRogers s t n`. -/
theorem erdosRogers_pos {s t n : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hn : 1 ≤ n) :
    1 ≤ erdosRogers s t n := by
  rw [le_erdosRogers_iff ht]
  intro G _
  have hsing : G.CliqueFreeOn (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) s := by
    rw [Finset.coe_singleton, cliqueFreeOn_singleton]
    exact hs
  simpa using le_maxCliqueFreeSubgraphCard hsing

end Defs

/-! ### 2. The Bollobás–Hind Bound (`t = s + 1`) and Sharpness Witness -/

section BollobasHind

/-- In any $K_{s+1}$-free graph `G`, every vertex neighborhood `G.neighborFinset v` is
$K_s$-free. -/
theorem cliqueFreeOn_neighborFinset {V : Type*} {G : SimpleGraph V} {s : ℕ}
    (hG : G.CliqueFree (s + 1)) (v : V) [Fintype (G.neighborSet v)] :
    G.CliqueFreeOn (G.neighborFinset v : Set V) s := by
  have huniv : G.CliqueFreeOn (Set.univ : Set V) (s + 1) := (cliqueFreeOn_univ G).mpr hG
  have hsub := CliqueFreeOn.of_succ G huniv (Set.mem_univ v)
  simpa [Set.univ_inter, coe_neighborFinset] using hsub

/-- **Bollobás–Hind (1991) graph inequality**: for `2 ≤ s`, every $K_{s+1}$-free finite graph `G`
satisfies
`Fintype.card V ≤ G.maxCliqueFreeSubgraphCard s * (G.maxCliqueFreeSubgraphCard s + 1)`. -/
theorem card_le_maxCliqueFreeSubgraphCard_mul_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    {s : ℕ} (hs : 2 ≤ s) (hG : G.CliqueFree (s + 1)) :
    Fintype.card V ≤ G.maxCliqueFreeSubgraphCard s * (G.maxCliqueFreeSubgraphCard s + 1) := by
  classical
  have hdeg : ∀ v : V, G.degree v ≤ G.maxCliqueFreeSubgraphCard s := fun v ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    exact le_maxCliqueFreeSubgraphCard (cliqueFreeOn_neighborFinset hG v)
  have hgreedy := G.card_le_mul_indepNum_of_degree_le hdeg
  have hind := G.indepNum_le_maxCliqueFreeSubgraphCard hs
  calc Fintype.card V ≤ (G.maxCliqueFreeSubgraphCard s + 1) * G.indepNum := hgreedy
    _ ≤ (G.maxCliqueFreeSubgraphCard s + 1) * G.maxCliqueFreeSubgraphCard s :=
        Nat.mul_le_mul_left _ hind
    _ = G.maxCliqueFreeSubgraphCard s * (G.maxCliqueFreeSubgraphCard s + 1) := Nat.mul_comm _ _

/-- Integer Bollobás–Hind inequality: `n ≤ erdosRogers s (s + 1) n * (erdosRogers s (s + 1) n + 1)`
for `2 ≤ s`. -/
theorem le_erdosRogers_mul_succ {s n : ℕ} (hs : 2 ≤ s) :
    n ≤ erdosRogers s (s + 1) n * (erdosRogers s (s + 1) n + 1) := by
  rcases n.eq_zero_or_pos with rfl | _
  · simp
  · obtain ⟨G, hcf, hcard⟩ :=
      exists_cliqueFree_maxCliqueFreeSubgraphCard_eq_erdosRogers
        (s := s) (t := s + 1) (n := n) (by omega)
    rw [← hcard]
    simpa using card_le_maxCliqueFreeSubgraphCard_mul_succ hs hcf

/-- **Bollobás–Hind (1991) bound**: for `2 ≤ s`, `Real.sqrt n - 1 ≤ erdosRogers s (s + 1) n`. -/
theorem le_erdosRogers_succ {s n : ℕ} (hs : 2 ≤ s) :
    Real.sqrt (n : ℝ) - 1 ≤ (erdosRogers s (s + 1) n : ℝ) := by
  have hmul : (n : ℝ) ≤ ((erdosRogers s (s + 1) n : ℝ) + 1) ^ 2 := by
    have hnat : n ≤ (erdosRogers s (s + 1) n + 1) ^ 2 :=
      (le_erdosRogers_mul_succ hs).trans (by nlinarith)
    exact_mod_cast hnat
  have hsq : Real.sqrt (n : ℝ) ≤ (erdosRogers s (s + 1) n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hmul⟩
  linarith

/-- Positive-vertex Bollobás–Hind bound: for `2 ≤ s` and `1 ≤ n`,
`Real.sqrt (n / 2) ≤ erdosRogers s (s + 1) n`. -/
theorem sqrt_div_two_le_erdosRogers_succ {s n : ℕ} (hs : 2 ≤ s) (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) / 2) ≤ (erdosRogers s (s + 1) n : ℝ) := by
  have hpos : 1 ≤ erdosRogers s (s + 1) n := erdosRogers_pos hs (by omega) hn
  have hnat : n ≤ 2 * erdosRogers s (s + 1) n ^ 2 :=
    (le_erdosRogers_mul_succ hs).trans (by nlinarith)
  have hreal : (n : ℝ) / 2 ≤ (erdosRogers s (s + 1) n : ℝ) ^ 2 := by
    have hr : (n : ℝ) ≤ 2 * (erdosRogers s (s + 1) n : ℝ) ^ 2 := by exact_mod_cast hnat
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hreal⟩

/-- **Bollobás–Hind sharpness witness**: the pentagon $C_5$ is $K_3$-free on `5` vertices with
no $3$-element independent set, proving `erdosRogers 2 3 5 ≤ 2` and hence
`(erdosRogers 2 3 5 : ℝ) < Real.sqrt 5`. -/
theorem erdosRogers_two_three_five_lt_sqrt :
    erdosRogers 2 3 5 ≤ 2 ∧ (erdosRogers 2 3 5 : ℝ) < Real.sqrt 5 := by
  let C5 : SimpleGraph (Fin 5) :=
    { Adj := fun i j ↦ (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun i h ↦ by rcases h with h | h <;> omega⟩ }
  have hcf : C5.CliqueFree 3 := by
    intro S hS
    rw [isNClique_iff] at hS
    rcases Finset.card_eq_three.mp hS.2 with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := hS.1 (Finset.mem_insert_self a _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self b _)) hab
    have h2 := hS.1 (Finset.mem_insert_self a _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))) hac
    have h3 := hS.1 (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))) hbc
    dsimp only [C5] at h1 h2 h3
    omega
  have hmax : C5.maxCliqueFreeSubgraphCard 2 ≤ 2 := by
    by_contra! hgt
    obtain ⟨S, hS_cf, hS_card⟩ :=
      C5.exists_cliqueFreeOn_card_eq_maxCliqueFreeSubgraphCard (s := 2) (by omega)
    have h3le : 3 ≤ S.card := hS_card ▸ hgt
    obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq h3le
    have hT_cf : C5.CliqueFreeOn (T : Set (Fin 5)) 2 :=
      CliqueFreeOn.subset C5 (Finset.coe_subset.mpr hTS) hS_cf
    rw [cliqueFreeOn_two] at hT_cf
    rcases Finset.card_eq_three.mp hT_card with ⟨a, b, c, hab, hac, hbc, rfl⟩
    have h1 := hT_cf (by simp) (by simp) hab
    have h2 := hT_cf (by simp) (by simp) hac
    have h3 := hT_cf (by simp) (by simp) hbc
    change ¬ C5.Adj a b at h1
    change ¬ C5.Adj a c at h2
    change ¬ C5.Adj b c at h3
    dsimp only [C5] at h1 h2 h3
    omega
  have h1 := erdosRogers_le_maxCliqueFreeSubgraphCard (s := 2) hcf
  rw [Fintype.card_fin] at h1
  have hle : erdosRogers 2 3 5 ≤ 2 := h1.trans hmax
  refine ⟨hle, ?_⟩
  have hle_r : (erdosRogers 2 3 5 : ℝ) ≤ 2 := by exact_mod_cast hle
  have h2lt : (2 : ℝ) < Real.sqrt 5 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  exact hle_r.trans_lt h2lt

end BollobasHind

end SimpleGraph
