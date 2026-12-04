/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.SymmetricFunction.Chromatic

/-!
# Crossing-Ascent Independent-Set Identities on Natural Unit-Interval Graphs

For a finite simple graph $G$ on a preordered vertex set $V$ and an independent set
$S \subseteq V$, define the crossing ascent count $\mathrm{crossAsc}_G(S)$ (resp. crossing
descent count $\mathrm{crossDes}_G(S)$) as the number of edges $\{u, v\}$ with $u < v$, $u \in S$,
$v \notin S$ (resp. $v \in S$, $u \notin S$). On any finite natural unit-interval graph, this module
establishes:

1. Complement cardinality bounds $\mathrm{crossDes}_G(S), \mathrm{crossAsc}_G(S) \le |V| - |S|$.
2. The $(1 - q)$-weighted independent-set normalization identities
   \[
     \sum_{S \in \mathrm{Ind}(G)} (1 - q)^{|S|} q^{|V| - |S| - \mathrm{crossDes}_G(S)} = 1
     \quad\text{and}\quad
     \sum_{S \in \mathrm{Ind}(G)} (1 - q)^{|S|} q^{|V| - |S| - \mathrm{crossAsc}_G(S)} = 1.
   \]

## Main declarations

- `SimpleGraph.crossAsc`, `SimpleGraph.crossAsc_def`,
  `SimpleGraph.crossDes`, `SimpleGraph.crossDes_def`.
- `SimpleGraph.IsNaturalUnitInterval.crossDes_le_card_compl`,
  `SimpleGraph.IsNaturalUnitInterval.crossAsc_le_card_compl`.
- `SimpleGraph.IsNaturalUnitInterval.sum_indepFinsets_crossDes`,
  `SimpleGraph.IsNaturalUnitInterval.sum_indepFinsets_crossAsc`.
-/

public section

namespace SimpleGraph

open Finset

section CrossingStats

/-- Number of ordered edges $u < v$ of $G$ crossing out of $S$ ($u \in S$ and $v \notin S$). -/
noncomputable def crossAsc {V : Type*} [Fintype V] [Preorder V] (G : SimpleGraph V)
    (S : Finset V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter
    fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card

/-- Definitional expansion of `SimpleGraph.crossAsc`. -/
theorem crossAsc_def {V : Type*} [Fintype V] [Preorder V] (G : SimpleGraph V)
    (S : Finset V) :
    G.crossAsc S = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S).card :=
  (rfl)

/-- Number of ordered edges $u < v$ of $G$ crossing into $S$ ($v \in S$ and $u \notin S$). -/
noncomputable def crossDes {V : Type*} [Fintype V] [Preorder V] (G : SimpleGraph V)
    (S : Finset V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (V × V)).filter
    fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.2 ∈ S ∧ p.1 ∉ S).card

/-- Definitional expansion of `SimpleGraph.crossDes`. -/
theorem crossDes_def {V : Type*} [Fintype V] [Preorder V] (G : SimpleGraph V)
    (S : Finset V) :
    G.crossDes S = by
      classical
      exact ((Finset.univ : Finset (V × V)).filter
        fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.2 ∈ S ∧ p.1 ∉ S).card :=
  (rfl)

private noncomputable def crossAscFinset {V : Type*} [Fintype V] [Preorder V]
    (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter
    fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S

private theorem crossAsc_eq_card_crossAscFinset {V : Type*} [Fintype V] [Preorder V]
    (G : SimpleGraph V) (S : Finset V) : G.crossAsc S = (crossAscFinset G S).card :=
  rfl

private theorem mem_crossAscFinset {V : Type*} [Fintype V] [Preorder V]
    {G : SimpleGraph V} {S : Finset V} {p : V × V} :
    p ∈ crossAscFinset G S ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.1 ∈ S ∧ p.2 ∉ S := by
  classical simp [crossAscFinset]

private noncomputable def crossDesFinset {V : Type*} [Fintype V] [Preorder V]
    (G : SimpleGraph V) (S : Finset V) : Finset (V × V) := by
  classical
  exact (Finset.univ : Finset (V × V)).filter
    fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.2 ∈ S ∧ p.1 ∉ S

private theorem crossDes_eq_card_crossDesFinset {V : Type*} [Fintype V] [Preorder V]
    (G : SimpleGraph V) (S : Finset V) : G.crossDes S = (crossDesFinset G S).card :=
  rfl

private theorem mem_crossDesFinset {V : Type*} [Fintype V] [Preorder V]
    {G : SimpleGraph V} {S : Finset V} {p : V × V} :
    p ∈ crossDesFinset G S ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ p.2 ∈ S ∧ p.1 ∉ S := by
  classical simp [crossDesFinset]

private theorem isIndepSet_coe_iff {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    G.IsIndepSet (S : Set V) ↔ ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v := by
  constructor
  · intro h u hu v hv hadj
    exact h (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) (G.ne_of_adj hadj) hadj
  · intro h u hu v hv _ hadj
    exact h u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) hadj

/-- On a natural unit-interval graph, every vertex outside an independent set $S$ has at most
one neighbor in $S$ above it, so `G.crossDes S ≤ Fintype.card V - S.card`. -/
theorem IsNaturalUnitInterval.crossDes_le_card_compl {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) {S : Finset V}
    (hS : S ∈ G.indepFinsets) : G.crossDes S ≤ Fintype.card V - S.card := by
  classical
  have hSind := (isIndepSet_coe_iff G S).mp ((G.mem_indepFinsets S).mp hS)
  have hiu := isNaturalUnitInterval_iff.mp hG
  rw [crossDes_eq_card_crossDesFinset, ← Finset.card_compl]
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ by
    rw [Finset.mem_coe, mem_crossDesFinset] at hp
    exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hp.2.2.2)) ?_
  intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  dsimp only at heq
  subst heq
  rw [Finset.mem_coe, mem_crossDesFinset] at h₁ h₂
  obtain ⟨hlt₁, hadj₁, hv₁, _⟩ := h₁
  obtain ⟨hlt₂, hadj₂, hv₂, _⟩ := h₂
  rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · exact (hSind v₁ hv₁ v₂ hv₂ (hiu hlt₁ hlt hadj₂).2).elim
  · rfl
  · exact (hSind v₂ hv₂ v₁ hv₁ (hiu hlt₂ hgt hadj₁).2).elim

/-- On a natural unit-interval graph, every vertex outside an independent set $S$ has at most
one neighbor in $S$ below it, so `G.crossAsc S ≤ Fintype.card V - S.card`. -/
theorem IsNaturalUnitInterval.crossAsc_le_card_compl {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} (hG : G.IsNaturalUnitInterval) {S : Finset V}
    (hS : S ∈ G.indepFinsets) : G.crossAsc S ≤ Fintype.card V - S.card := by
  classical
  have hSind := (isIndepSet_coe_iff G S).mp ((G.mem_indepFinsets S).mp hS)
  have hiu := isNaturalUnitInterval_iff.mp hG
  rw [crossAsc_eq_card_crossAscFinset, ← Finset.card_compl]
  refine Finset.card_le_card_of_injOn Prod.snd (fun p hp ↦ by
    rw [Finset.mem_coe, mem_crossAscFinset] at hp
    exact Finset.mem_coe.mpr (Finset.mem_compl.mpr hp.2.2.2)) ?_
  intro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
  dsimp only at heq
  subst heq
  rw [Finset.mem_coe, mem_crossAscFinset] at h₁ h₂
  obtain ⟨hlt₁, hadj₁, hu₁, _⟩ := h₁
  obtain ⟨hlt₂, hadj₂, hu₂, _⟩ := h₂
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact (hSind u₁ hu₁ u₂ hu₂ (hiu hlt hlt₂ hadj₁).1).elim
  · rfl
  · exact (hSind u₂ hu₂ u₁ hu₁ (hiu hgt hlt₁ hadj₂).1).elim

private theorem sum_indepFinsets_crossDes_aux (R : Type*) [CommRing R] (q : R) :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [LinearOrder V], Fintype.card V = n →
      ∀ {G : SimpleGraph V}, G.IsNaturalUnitInterval →
        ∑ S ∈ G.indepFinsets,
            (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ hn G hG
    cases n with
    | zero =>
      have hE : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
      have huniq : G.indepFinsets = {∅} := by
        ext S
        rw [G.mem_indepFinsets, isIndepSet_coe_iff, Finset.mem_singleton]
        exact ⟨fun _ ↦ Finset.eq_empty_of_isEmpty S, fun _ u _ ↦ isEmptyElim u⟩
      rw [huniq, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, hn]
      simp
    | succ m =>
      classical
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      let vmax : V := Finset.univ.max' Finset.univ_nonempty
      let V1 := {v : V // v ≠ vmax}
      let G1 : SimpleGraph V1 := G.induce {v : V | v ≠ vmax}
      have hG1 : G1.IsNaturalUnitInterval := hG.induce _
      let V2 := {v : V // v ≠ vmax ∧ ¬ G.Adj v vmax}
      let G2 : SimpleGraph V2 := G.induce {v : V | v ≠ vmax ∧ ¬ G.Adj v vmax}
      have hG2 : G2.IsNaturalUnitInterval := hG.induce _
      have hvmax_le : ∀ v : V, v ≤ vmax := fun v ↦
        Finset.le_max' Finset.univ v (Finset.mem_univ v)
      have hvmax_lt_iff : ∀ v : V, v < vmax ↔ v ≠ vmax := fun v ↦
        ⟨ne_of_lt, fun h ↦ lt_of_le_of_ne (hvmax_le v) h⟩
      have hcard_V1 : Fintype.card V1 = m := by
        have heq : (Finset.univ.erase vmax).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ vmax), Finset.card_univ, hn]
          rfl
        rw [← heq]
        refine Fintype.card_of_subtype (Finset.univ.erase vmax) ?_
        intro x; simp
      let nbrs : Finset V := Finset.univ.filter fun u ↦ u ≠ vmax ∧ G.Adj u vmax
      have hcard_split_V : Fintype.card V = Fintype.card V2 + nbrs.card + 1 := by
        let S2 : Finset V := Finset.univ.filter fun u ↦ u ≠ vmax ∧ ¬ G.Adj u vmax
        have hcard_S2 : S2.card = Fintype.card V2 :=
          (Fintype.card_of_subtype S2 fun x ↦ by simp [S2]).symm
        have hunion : Finset.univ.erase vmax = S2 ∪ nbrs := by
          ext u; simp [S2, nbrs]; tauto
        have hdisj : Disjoint S2 nbrs := by
          rw [Finset.disjoint_left]; intro u h1 h2
          exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
        rw [← Finset.card_univ, ← Finset.card_erase_add_one (Finset.mem_univ vmax), hunion,
          Finset.card_union_of_disjoint hdisj, hcard_S2]
      have hpart : G.indepFinsets =
          G.indepFinsets.filter (fun S ↦ vmax ∉ S) ∪
            G.indepFinsets.filter (fun S ↦ vmax ∈ S) := by
        ext S; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj_part : Disjoint (G.indepFinsets.filter fun S ↦ vmax ∉ S)
          (G.indepFinsets.filter fun S ↦ vmax ∈ S) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [hpart, Finset.sum_union hdisj_part]
      have hsum1 : ∑ S ∈ G.indepFinsets.filter (fun S ↦ vmax ∉ S),
          (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) = q := by
        have ih1 := ih m (Nat.lt_succ_self m) hcard_V1 hG1
        have hbij1 : ∑ S ∈ G.indepFinsets.filter (fun S ↦ vmax ∉ S),
              (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) =
            ∑ S1 ∈ G1.indepFinsets,
              (1 - q) ^ S1.card * q ^ (Fintype.card V1 - S1.card - G1.crossDes S1) * q := by
          symm
          refine Finset.sum_bij (fun S1 _ ↦ S1.image Subtype.val) ?_ ?_ ?_ ?_
          · intro S1 hS1
            rw [Finset.mem_filter, G.mem_indepFinsets, isIndepSet_coe_iff]
            have hS1' := (isIndepSet_coe_iff G1 S1).mp ((G1.mem_indepFinsets S1).mp hS1)
            refine ⟨fun u hu v hv hadj ↦ ?_, fun hvmax ↦ ?_⟩
            · rw [Finset.mem_image] at hu hv
              obtain ⟨u', hu', rfl⟩ := hu
              obtain ⟨v', hv', rfl⟩ := hv
              exact hS1' u' hu' v' hv' hadj
            · rw [Finset.mem_image] at hvmax
              obtain ⟨⟨_, hu⟩, _, heq⟩ := hvmax
              exact hu heq
          · intro S₁ _ S₂ _ heq
            exact Finset.image_injective Subtype.val_injective heq
          · intro S hS
            rw [Finset.mem_filter, G.mem_indepFinsets, isIndepSet_coe_iff] at hS
            let S1 : Finset V1 := Finset.univ.filter fun u : V1 ↦ u.1 ∈ S
            refine ⟨S1, (G1.mem_indepFinsets S1).mpr ((isIndepSet_coe_iff G1 S1).mpr
              fun u hu v hv ↦ hS.1 _ (Finset.mem_filter.mp hu).2 _
                (Finset.mem_filter.mp hv).2), ?_⟩
            ext u
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S1]
            exact ⟨fun ⟨_, hx, hxu⟩ ↦ hxu ▸ hx,
              fun hu ↦ ⟨⟨u, fun h ↦ hS.2 (h ▸ hu)⟩, hu, rfl⟩⟩
          · intro S1 hS1
            have hcard1 : (S1.image Subtype.val).card = S1.card :=
              Finset.card_image_of_injective S1 Subtype.val_injective
            have hcd1 : G.crossDes (S1.image Subtype.val) = G1.crossDes S1 := by
              rw [crossDes_eq_card_crossDesFinset, crossDes_eq_card_crossDesFinset]
              refine Finset.card_bij (fun p hp ↦ by
                rw [mem_crossDesFinset] at hp
                have hu : p.1 ≠ vmax := fun h ↦ lt_irrefl vmax (by
                  have hlt := lt_of_lt_of_le hp.1 (hvmax_le p.2)
                  rwa [h] at hlt)
                have hv : p.2 ≠ vmax := by
                  obtain ⟨⟨v, hv'⟩, _, heq⟩ := Finset.mem_image.mp hp.2.2.1
                  exact heq ▸ hv'
                exact (⟨p.1, hu⟩, ⟨p.2, hv⟩)) ?_ ?_ ?_
              · intro p hp
                rw [mem_crossDesFinset] at hp ⊢
                refine ⟨hp.1, hp.2.1, ?_, fun hmem ↦ hp.2.2.2 (Finset.mem_image_of_mem _ hmem)⟩
                obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hp.2.2.1
                convert hv' using 1; exact Subtype.ext heq.symm
              · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
                exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
                  (congrArg Subtype.val (congrArg Prod.snd heq))
              · intro ⟨u, v⟩ huv
                rw [mem_crossDesFinset] at huv
                refine ⟨(u.1, v.1), mem_crossDesFinset.mpr ⟨huv.1, huv.2.1,
                  Finset.mem_image_of_mem _ huv.2.2.1, fun hmem ↦ ?_⟩, rfl⟩
                obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hmem
                exact huv.2.2.2 (Subtype.ext heq ▸ hu')
            have hle1 : G1.crossDes S1 ≤ Fintype.card V1 - S1.card :=
              hG1.crossDes_le_card_compl hS1
            have hS1_le : S1.card ≤ Fintype.card V1 := Finset.card_le_univ S1
            have hexp : Fintype.card V - (S1.image Subtype.val).card -
                G.crossDes (S1.image Subtype.val) =
                (Fintype.card V1 - S1.card - G1.crossDes S1) + 1 := by
              rw [hcard1, hcd1, hn, hcard_V1]; omega
            rw [hexp, hcard1, pow_succ, mul_assoc]
        rw [hbij1, ← Finset.sum_mul, ih1, one_mul]
      have hsum2 : ∑ S ∈ G.indepFinsets.filter (fun S ↦ vmax ∈ S),
          (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) = 1 - q := by
        have ih2 := ih (Fintype.card V2) (by omega) rfl hG2
        have hbij2 : ∑ S ∈ G.indepFinsets.filter (fun S ↦ vmax ∈ S),
              (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) =
            ∑ S2 ∈ G2.indepFinsets, (1 - q) *
              ((1 - q) ^ S2.card * q ^ (Fintype.card V2 - S2.card - G2.crossDes S2)) := by
          symm
          refine Finset.sum_bij (fun S2 _ ↦ insert vmax (S2.image Subtype.val)) ?_ ?_ ?_ ?_
          · intro S2 hS2
            rw [Finset.mem_filter, G.mem_indepFinsets, isIndepSet_coe_iff]
            have hS2' := (isIndepSet_coe_iff G2 S2).mp ((G2.mem_indepFinsets S2).mp hS2)
            refine ⟨fun u hu v hv hadj ↦ ?_, Finset.mem_insert_self _ _⟩
            rcases Finset.mem_insert.mp hu with rfl | hu' <;>
              rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact G.loopless.irrefl _ hadj
            · obtain ⟨v', _, rfl⟩ := Finset.mem_image.mp hv'
              exact v'.2.2 hadj.symm
            · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu'
              exact u'.2.2 hadj
            · obtain ⟨u', hu'', rfl⟩ := Finset.mem_image.mp hu'
              obtain ⟨v', hv'', rfl⟩ := Finset.mem_image.mp hv'
              exact hS2' u' hu'' v' hv'' hadj
          · intro S₁ _ S₂ _ heq
            have hv1 : vmax ∉ S₁.image Subtype.val := by
              intro h; obtain ⟨⟨_, hne, _⟩, _, hval⟩ := Finset.mem_image.mp h; exact hne hval
            have hv2 : vmax ∉ S₂.image Subtype.val := by
              intro h; obtain ⟨⟨_, hne, _⟩, _, hval⟩ := Finset.mem_image.mp h; exact hne hval
            have herase := congrArg (Finset.erase · vmax) heq
            rw [Finset.erase_insert hv1, Finset.erase_insert hv2] at herase
            exact Finset.image_injective Subtype.val_injective herase
          · intro S hS
            rw [Finset.mem_filter, G.mem_indepFinsets, isIndepSet_coe_iff] at hS
            let S2 : Finset V2 := Finset.univ.filter fun u : V2 ↦ u.1 ∈ S
            refine ⟨S2, (G2.mem_indepFinsets S2).mpr ((isIndepSet_coe_iff G2 S2).mpr
              fun u hu v hv ↦ hS.1 _ (Finset.mem_filter.mp hu).2 _
                (Finset.mem_filter.mp hv).2), ?_⟩
            ext u
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
              true_and, S2]
            constructor
            · rintro (rfl | ⟨_, hx, rfl⟩)
              · exact hS.2
              · exact hx
            · intro hu
              by_cases hum : u = vmax
              · exact Or.inl hum
              · exact Or.inr ⟨⟨u, hum, fun hadj ↦ hS.1 u hu vmax hS.2 hadj⟩, hu, rfl⟩
          · intro S2 hS2
            let S := insert vmax (S2.image Subtype.val)
            have hvmax_not : vmax ∉ S2.image Subtype.val := by
              intro h; obtain ⟨⟨_, hne', _⟩, _, heq⟩ := Finset.mem_image.mp h; exact hne' heq
            have hcardS : S.card = S2.card + 1 := by
              rw [Finset.card_insert_of_notMem hvmax_not,
                Finset.card_image_of_injective S2 Subtype.val_injective]
            have hcd2 : G.crossDes S = nbrs.card + G2.crossDes S2 := by
              let D := crossDesFinset G S
              have hDpart : D = D.filter (fun p ↦ p.2 = vmax) ∪
                  D.filter (fun p ↦ p.2 ≠ vmax) := by
                ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              have hDdisj : Disjoint (D.filter fun p ↦ p.2 = vmax)
                  (D.filter fun p ↦ p.2 ≠ vmax) := by
                rw [Finset.disjoint_left]; intro p h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              rw [crossDes_eq_card_crossDesFinset, show crossDesFinset G S = D from rfl,
                hDpart, Finset.card_union_of_disjoint hDdisj]
              congr 1
              · refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
                · intro p hp
                  have hp' := mem_crossDesFinset.mp (Finset.mem_filter.mp hp).1
                  have hp2 := (Finset.mem_filter.mp hp).2
                  rw [Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, (hvmax_lt_iff _).mp (hp2 ▸ hp'.1), hp2 ▸ hp'.2.1⟩
                · intro ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq
                  exact Prod.ext heq ((Finset.mem_filter.mp h₁).2.trans
                    (Finset.mem_filter.mp h₂).2.symm)
                · intro u hu
                  rw [Finset.mem_filter] at hu
                  have huS : u ∉ S := by
                    intro hus
                    rcases Finset.mem_insert.mp hus with rfl | hu'
                    · exact hu.2.1 rfl
                    · obtain ⟨u', _, rfl⟩ := Finset.mem_image.mp hu'
                      exact u'.2.2 hu.2.2
                  exact ⟨(u, vmax), Finset.mem_filter.mpr ⟨mem_crossDesFinset.mpr
                    ⟨(hvmax_lt_iff u).mpr hu.2.1, hu.2.2,
                      Finset.mem_insert_self _ _, huS⟩, rfl⟩, rfl⟩
              · rw [crossDes_eq_card_crossDesFinset]
                refine Finset.card_bij (fun p hp ↦ by
                  have hp' := mem_crossDesFinset.mp (Finset.mem_filter.mp hp).1
                  have hp2 := (Finset.mem_filter.mp hp).2
                  have hvS2 : p.2 ∈ S2.image Subtype.val :=
                    (Finset.mem_insert.mp hp'.2.2.1).resolve_left hp2
                  have hv_not : ¬ G.Adj p.2 vmax := by
                    obtain ⟨v', _, heq⟩ := Finset.mem_image.mp hvS2
                    exact heq ▸ v'.2.2
                  have hu_ne : p.1 ≠ vmax := fun h ↦ lt_irrefl vmax (by
                    have hlt := lt_of_lt_of_le hp'.1 (hvmax_le p.2)
                    rwa [h] at hlt)
                  have hu_not : ¬ G.Adj p.1 vmax := fun hadj ↦
                    hv_not (isNaturalUnitInterval_iff.mp hG
                      hp'.1 ((hvmax_lt_iff p.2).mpr hp2) hadj).2
                  exact (⟨p.1, hu_ne, hu_not⟩, ⟨p.2, hp2, hv_not⟩)) ?_ ?_ ?_
                · intro p hp
                  have hp' := mem_crossDesFinset.mp (Finset.mem_filter.mp hp).1
                  have hp2 := (Finset.mem_filter.mp hp).2
                  have hvS2 : p.2 ∈ S2.image Subtype.val :=
                    (Finset.mem_insert.mp hp'.2.2.1).resolve_left hp2
                  rw [mem_crossDesFinset]
                  refine ⟨hp'.1, hp'.2.1, ?_, fun hmem ↦ hp'.2.2.2
                    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))⟩
                  obtain ⟨v', hv', heq⟩ := Finset.mem_image.mp hvS2
                  convert hv' using 1; exact Subtype.ext heq.symm
                · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
                  exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst heq))
                    (congrArg Subtype.val (congrArg Prod.snd heq))
                · intro ⟨u, v⟩ huv
                  rw [mem_crossDesFinset] at huv
                  have huS : u.1 ∉ S := by
                    intro hus
                    rcases Finset.mem_insert.mp hus with h | hu'
                    · exact u.2.1 h
                    · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp hu'
                      exact huv.2.2.2 (Subtype.ext heq ▸ hu')
                  exact ⟨(u.1, v.1), Finset.mem_filter.mpr ⟨mem_crossDesFinset.mpr
                    ⟨huv.1, huv.2.1,
                      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ huv.2.2.1), huS⟩,
                    v.2.1⟩, rfl⟩
            have hle2 : G2.crossDes S2 ≤ Fintype.card V2 - S2.card :=
              hG2.crossDes_le_card_compl hS2
            have hS2_le : S2.card ≤ Fintype.card V2 := Finset.card_le_univ S2
            have hexp : Fintype.card V - S.card - G.crossDes S =
                Fintype.card V2 - S2.card - G2.crossDes S2 := by
              rw [hcard_split_V, hcardS, hcd2]; omega
            change _ = (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S)
            rw [hexp, hcardS, pow_succ', mul_assoc]
        rw [hbij2, ← Finset.mul_sum, ih2, mul_one]
      rw [hsum1, hsum2, add_sub_cancel]

/-- On a finite natural unit-interval graph $G$ over any commutative ring $R$,
$\sum_{S \in \mathrm{Ind}(G)} (1 - q)^{|S|} q^{|V| - |S| - \mathrm{crossDes}_G(S)} = 1$. -/
theorem IsNaturalUnitInterval.sum_indepFinsets_crossDes (R : Type*) [CommRing R] (q : R)
    {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) :
    ∑ S ∈ G.indepFinsets,
        (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossDes S) = 1 :=
  sum_indepFinsets_crossDes_aux R q (Fintype.card V) rfl hG

/-- On a finite natural unit-interval graph $G$ over any commutative ring $R$,
$\sum_{S \in \mathrm{Ind}(G)} (1 - q)^{|S|} q^{|V| - |S| - \mathrm{crossAsc}_G(S)} = 1$. -/
theorem IsNaturalUnitInterval.sum_indepFinsets_crossAsc (R : Type*) [CommRing R] (q : R)
    {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    (hG : G.IsNaturalUnitInterval) :
    ∑ S ∈ G.indepFinsets,
        (1 - q) ^ S.card * q ^ (Fintype.card V - S.card - G.crossAsc S) = 1 := by
  classical
  let G' : SimpleGraph Vᵒᵈ := G.comap OrderDual.ofDual
  have hiu := isNaturalUnitInterval_iff.mp hG
  have hG' : G'.IsNaturalUnitInterval :=
    isNaturalUnitInterval_iff.mpr fun u v w huv hvw hadj ↦ by
      have hadj' : G.Adj (OrderDual.ofDual w) (OrderDual.ofDual u) := hadj.symm
      have h1 := hiu (OrderDual.ofDual_lt_ofDual.mpr hvw) (OrderDual.ofDual_lt_ofDual.mpr huv) hadj'
      exact ⟨h1.2.symm, h1.1.symm⟩
  have hid := hG'.sum_indepFinsets_crossDes R q
  conv_rhs => rw [← hid]
  refine Finset.sum_bij (fun S _ ↦ S.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩)
    ?_ ?_ ?_ ?_
  · intro S hS
    rw [G.mem_indepFinsets, isIndepSet_coe_iff] at hS
    rw [G'.mem_indepFinsets, isIndepSet_coe_iff]
    intro u hu v hv hadj
    obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact hS u' hu' v' hv' hadj
  · intro _ _ _ _ heq
    exact Finset.map_injective ⟨OrderDual.toDual, OrderDual.toDual.injective⟩ heq
  · intro S' hS'
    rw [G'.mem_indepFinsets, isIndepSet_coe_iff] at hS'
    refine ⟨S'.map ⟨OrderDual.ofDual, OrderDual.ofDual.injective⟩,
      (G.mem_indepFinsets _).mpr ((isIndepSet_coe_iff _ _).mpr fun u hu v hv hadj ↦ ?_), ?_⟩
    · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
      exact hS' u' hu' v' hv' hadj
    · ext u
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨a, ⟨b, hb, hab⟩, ha⟩ ↦ by subst hab; simpa using ha ▸ hb,
        fun hu ↦ ⟨OrderDual.ofDual u, ⟨u, hu, rfl⟩, rfl⟩⟩
  · intro S _
    have hcard : (S.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩).card = S.card :=
      Finset.card_map _
    have hcd : G'.crossDes (S.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) =
        G.crossAsc S := by
      rw [crossDes_eq_card_crossDesFinset, crossAsc_eq_card_crossAscFinset]
      symm
      refine Finset.card_bij (fun p _ ↦ (OrderDual.toDual p.2, OrderDual.toDual p.1))
        ?_ ?_ ?_
      · intro ⟨u, v⟩ hp
        rw [mem_crossAscFinset] at hp
        rw [mem_crossDesFinset]
        exact ⟨OrderDual.toDual_lt_toDual.mpr hp.1, hp.2.1.symm,
          Finset.mem_map.mpr ⟨u, hp.2.2.1, rfl⟩, fun hmem ↦ by
            obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hmem
            exact hp.2.2.2 (OrderDual.toDual.injective hxv ▸ hx)⟩
      · intro ⟨_, _⟩ _ ⟨_, _⟩ _ heq
        exact Prod.ext (OrderDual.toDual.injective (congrArg Prod.snd heq))
          (OrderDual.toDual.injective (congrArg Prod.fst heq))
      · intro ⟨u', v'⟩ huv
        rw [mem_crossDesFinset] at huv
        obtain ⟨v, hv, hvv⟩ := Finset.mem_map.mp huv.2.2.1
        have hv' : OrderDual.ofDual v' = v := by
          simpa using congrArg OrderDual.ofDual hvv.symm
        refine ⟨(OrderDual.ofDual v', OrderDual.ofDual u'), mem_crossAscFinset.mpr
          ⟨OrderDual.ofDual_lt_ofDual.mpr huv.1, huv.2.1.symm,
            hv' ▸ hv,
            fun hmem ↦ huv.2.2.2 (Finset.mem_map.mpr ⟨_, hmem, rfl⟩)⟩, rfl⟩
    rw [hcard, hcd, Fintype.card_orderDual]

end CrossingStats

end SimpleGraph
